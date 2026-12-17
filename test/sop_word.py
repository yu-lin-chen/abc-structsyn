"""SOP and AIG front ends, compared on fresh circuits without data-set names."""
from pathlib import Path
import os
import random
import re
import subprocess
import tempfile

abc = os.environ.get("ABC", str(Path(__file__).resolve().parents[1] / "abc"))
if os.path.sep in abc:
    abc = str(Path(abc).resolve())
if not __debug__:
    raise RuntimeError("Checks require assertions")


def invoke(d, cmds, verify=False):
    tail = "; print_stats; write_aiger -s result.aig"
    if verify:
        tail += "; cec -T 40 in.blif result.aig"
    text = subprocess.check_output(
        [abc, "-s", "-c", "read_blif in.blif; " + cmds + tail],
        cwd=d, text=True, stderr=subprocess.STDOUT, timeout=90
    )
    pairs = re.findall(r"\band\s*=\s*(\d+)\s+lev\s*=\s*(\d+)", text)
    assert pairs and "Error:" not in text and "unknown command" not in text, text
    if verify:
        assert "Networks are equivalent" in text, text
    return tuple(map(int, pairs[-1])), text


def cube(p, collision=False):
    rng = random.Random(53)
    pins = ["a%d" % j for j in range(26)]
    rng.shuffle(pins)
    address = pins[1:16:3]
    other = [t for t in pins if t not in address]
    row_ctrl = [rng.sample(other[:8], 3) for _ in range(32)]
    lines = [".model c", ".inputs " + " ".join(pins),
             ".outputs " + " ".join("q%d" % i for i in range(10))]
    for i in range(10):
        pi = pins.copy()
        rng.shuffle(pi)
        lines.append(".names " + " ".join(pi) + " q%d" % i)
        for a, ctrl in enumerate(row_ctrl):
            pattern = dict(zip(address, f"{a:05b}"))
            pattern.update(dict(zip(ctrl, f"{a%8:03b}")))
            data = rng.sample(other[8:], 3)
            pattern.update(dict(zip(data, "101")))
            lines.append("".join(pattern.get(x, "-") for x in pi) + " 1")
            if collision and i == a == 0:
                pattern[data[0]] = "0"
                lines.append("".join(pattern.get(x, "-") for x in pi) + " 1")
    p.write_text("\n".join(lines + [".end", ""]))


def route(p, shift=False, damage=False, expanded=False):
    rng = random.Random(625)
    n = 173 if shift else 37
    pi, body = [], []
    serial = iter(rng.sample(range(1_000_000), 50000))

    def fresh():
        return "z"+str(next(serial))

    def word(w=n):
        v = [fresh() for _ in range(w)]
        pi.extend(v)
        return v

    def gate(args, tt):
        z = fresh()
        body.append(".names " + " ".join(args+[z]) + "\n" + tt)
        return z

    def AND(x, y):
        return gate([x, y], "11 1")

    def OR(x, y):
        return gate([x, y], "-1 1\n1- 1")

    if shift:
        v = word()
        mode = word(1)[0]
        ds = [1 << i for i in range(n.bit_length())]
        rng.shuffle(ds)
        for d in ds:
            s = word(1)[0]
            if expanded:
                v = [OR(gate([s, v[i]], "01 1"),
                        AND(s, v[i-d] if i >= d else AND(mode, v[i-d]))) for i in range(n)]
                continue
            v = [gate([s, v[i], v[i-d] if i >= d else AND(mode, v[i-d])],
                      "01- 1\n1-1 1") for i in range(n)]
    else:
        v, x, y, w = [word() for _ in range(4)]
        for j in range(6):
            sel = word(2)
            mask = [gate(sel, f"{i:02b} 1") for i in range(4)]
            row = []
            for i in range(n):
                opts = [v[i], w[i] if not j else v[(i+j)%n], x[(i+3*j)%n], y[(i+7*j)%n]]
                if damage and i == 2 and j == 4:
                    opts[1] = v[3]
                parts = [AND(a, b) for a,b in zip(opts, mask)]
                rng.shuffle(parts)
                row.append(OR(OR(*parts[:2]), OR(*parts[2:])))
            v = row
    rng.shuffle(v)
    rng.shuffle(pi)
    rng.shuffle(body)
    p.write_text("\n".join([".model route", ".inputs "+" ".join(pi),
                            ".outputs "+" ".join(v)] + body + [".end", ""]))


with tempfile.TemporaryDirectory() as root:
    wd = Path(root)
    p = wd/"in.blif"
    cube(p)
    start = invoke(wd, "strash")[0]
    outcome, log = invoke(wd, "cubesyn -f -v", True)
    assert "extract SOP " in log and outcome[0] < start[0], log
    assert invoke(wd, "structsyn -R 0 -f -v", True)[0] == outcome
    searched, log = invoke(wd, "structsyn -f -R 1 -N 0 -G 1 -v", True)
    assert "extracted SOP cubes" in log and "random 1/1 from cubesyn " in log, log
    seeds = re.findall(r"randomsyn input: And =\s*(\d+)\s+Lev =\s*(\d+)", log)
    assert [tuple(map(int, seed)) for seed in seeds] == [outcome] and searched <= outcome, log
    best, log = invoke(wd, "bestsyn -f -R 0 -v", True)
    assert "bestsyn extracted SOP cubes before strash" in log and best <= outcome, log
    assert len(re.findall(r"^bestsyn start ", log, re.M)) == 5, log
    assert invoke(wd, "cubesyn -f -D 1")[0] == start
    assert invoke(wd, "strash; cubesyn -f")[0] == start
    assert invoke(wd, "cubesyn -f -K 5 -A 0")[0] == start
    print("PASS scattered address and shuffled column order", start, outcome)
    cube(p, True)
    assert "extract SOP-miss" in invoke(wd, "cubesyn -v -f")[1]
    for shift in (False, True):
        route(p, shift)
        start = invoke(wd, "strash")[0]
        results = []
        for cmd in ["muxsyn", "strash; muxsyn", "strash; &get -n; &muxsyn"]:
            suffix = "; &put" if "&get" in cmd else ""
            out, log = invoke(wd, cmd+" -m 16 -v"+suffix, verify=not shift)
            assert out[0] < start[0] and "CEC proved" in log, log
            results.append(out)
        assert len(set(results))==1, results
        assert invoke(wd, "muxsyn -m 16 -l 1")[0] == start
        if not shift:
            cost, log = invoke(wd, "structsyn -f -R 1 -N 0 -G 1 -v", True)
            assert cost <= results[0] and "start offset+resub from muxsyn" in log, log
            assert "random 1/" in log and "from muxsyn  AND " in log, log
            print("PASS identified offset routing, resubstitution and random refinement")
        print("PASS word routing with shuffled ports and nodes", start, results)
    route(p, shift=True, expanded=True)
    cost, log = invoke(wd, "muxsyn -m 16 -v")
    assert "route SOP view" in log and "route AIG view" in log and cost == results[0], log
    print("PASS expanded selection logic recovered after strash")
    route(p, damage=True)
    assert invoke(wd, "strash")[0] == invoke(wd, "muxsyn -m 16")[0]
    print("PASS malformed route rejected")

