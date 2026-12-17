"""Regression checks for structsyn. No external circuits or abc.rc required."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

from bestsyn import generate
from cubesyn_xorwin import write_cube, write_xor

if not __debug__:
    raise RuntimeError("Run without -O")
abc = os.getenv("ABC", str(Path(__file__).resolve().parents[1] / "abc"))
if os.path.sep in abc:
    abc = str(Path(abc).resolve())


def run(d, script, failure=False):
    p = subprocess.run([abc, "-s", "-c", script], cwd=d,
                       capture_output=True, text=True, timeout=80)
    log = p.stdout + p.stderr
    assert p.returncode >= 0 and "Assertion" not in log, log
    if failure:
        assert "structsyn winner " not in log, log
    else:
        assert p.returncode == 0 and "failed" not in log and "unknown command" not in log, log
    return log


def stats(log):
    return [tuple(map(int, x)) for x in re.findall(r"\band\s*=\s*(\d+)\s+lev\s*=\s*(\d+)", log)]


def random_starts(log, flags):
    """Compare each randomsyn input against its own named source."""
    profile = re.search(r"structsyn profile \S+  AND (\d+)  lev (\d+)", log)
    original = tuple(map(int, profile.groups()))
    sources = {"input": original}
    for tag, n, h, parent in re.findall(
        r"^structsyn trial (\S+)\s+AND (\d+)  lev (\d+) .*?  from (\S+)$", log, re.M
    ):
        assert parent in sources, log
        if tag != "randomsyn":
            sources[tag] = (int(n), int(h))
    starts = re.findall(r"structsyn random \d+/\d+ from (\S+)  AND (\d+)  lev (\d+)", log)
    actual = re.findall(r"randomsyn input: And =\s*(\d+)\s+Lev =\s*(\d+)", log)
    assert [(n, h) for _, n, h in starts] == actual, log
    names = [name for name, _, _ in starts]
    assert len(names) == len(set(names)), log
    if "-R 0" in flags or not original[0]:
        assert not names, log
        return names
    assert names and log.count("structsyn trial randomsyn ") == len(names), log
    for tag, n, h in starts:
        assert sources[tag] == (int(n), int(h)), log
        if tag != "input":
            assert sources[tag] < original, log
    first = log.index("structsyn random starts")
    assert all(t == "randomsyn" for t in re.findall(r"structsyn trial (\S+)", log[first:])), log
    if "-r" not in flags and "input" in names:
        assert names == ["input"], log
    return names


def check(d, flags, classes, steps):
    log = run(d, f"read_blif graph.blif; strash; print_stats; structsyn -v {flags}; "
                 "print_stats; write_aiger -s out.aig; &put; print_stats; cec -T 30 graph.blif out.aig")
    a, b, c = stats(log)
    assert b == c and b <= a and "Networks are equivalent" in log, log
    if "-l" in flags:
        assert b[1] <= a[1], log
    kind = re.search(r"structsyn profile (\S+) ", log)[1]
    trials = re.findall(r"structsyn trial (\S+) ", log)
    assert kind in classes and set(steps) <= set(trials), log
    random_starts(log, flags)
    print("PASS", kind, flags, trials, a, b)
    return log


def decoder(p):
    columns = [f"s{i}" for i in range(5)]
    data = [f"d{i}" for i in range(64)]
    lines = [".model test", ".inputs " + " ".join(columns + data), ".outputs p q"]
    for j, name in enumerate(["p", "q"]):
        lines.append(".names " + " ".join(columns + data[j*32:(j+1)*32] + [name]))
        for addr in range(32):
            lines.append(f"{addr:05b}" + "-" * addr + "1" + "-" * (31-addr) + " 1")
    p.write_text("\n".join(lines + [".end", ""]))


def exercise(d):
    # Reuse a single path, including for unrelated functions.
    p = d / "graph.blif"
    generate(p)
    plan = run(d, "read_blif graph.blif; print_stats; structsyn -p; print_stats")
    raw = re.findall(r"\bnd\s*=\s*(\d+)", plan)
    assert len(raw) == 2 and raw[0] == raw[1] and "structsyn plan" in plan, plan
    assert "structsyn trial" not in plan and "structsyn winner" not in plan, plan
    assert "randomsyn on each distinct improvement" in plan and "randomsyn input:" not in plan, plan
    quick = "-f -N 0 -R 1 -G 2 -S 22 -T 2"
    r = check(d, quick, ["xor"], ["xorwin"])
    assert random_starts(r, quick)[0] == "xorwin", r
    assert "nNoImpr=0 TimeOut=2 Seed=22 Rounds=1 GiaPick=2" in r, r
    assert "structsyn trial dc2 " not in r, r
    forced = check(d, quick + " -r", ["xor"], ["xorwin", "dc2", "randomsyn"])
    assert stats(forced)[1] <= stats(r)[1]
    assert {"input", "xorwin"} <= set(random_starts(forced, quick + " -r")), forced
    check(d, quick + " -l", ["xor"], ["xorwin", "randomsyn"])
    check(d, "-l -f -R 0", ["xor"], ["xorwin"])
    # Thirteen parity outputs exercise the extra dictionary width without
    # needing a large file. Duplicate POs preserve the known first solution.
    data = p.read_text().replace("out5 out6\n", "out5 out6 " +
                                 " ".join(f"copy{x}" for x in range(6)) + "\n")
    p.write_text(data.replace(".end", "".join(
        f".names out{x} copy{x}\n1 1\n" for x in range(6)) + ".end"))
    check(d, "-f -R 0", ["xor"], ["xorwin", "xor-wide"])
    check(d, quick, ["xor"], ["xorwin", "xor-wide", "randomsyn"])
    write_xor(p)
    check(d, quick, ["mixed-xor", "xor+mux"], ["xorwin", "randomsyn"])
    write_cube(p)
    # With extra common columns the SOP detector may fall back to AIG cofactors.
    rawcube = run(d, "read_blif graph.blif; structsyn -v " + quick +
                  "; print_stats; write_aiger -s out.aig; &put; print_stats; cec -T 30 graph.blif out.aig")
    assert "structsyn profile cube " in rawcube and "Networks are equivalent" in rawcube, rawcube
    assert random_starts(rawcube, quick) == ["cubesyn"] and stats(rawcube)[0] == stats(rawcube)[1], rawcube
    # Put the 5 address signals first without changing the function.
    lines = p.read_text().splitlines()
    pi = lines[1].split()[1:]
    lines[1] = ".inputs " + " ".join(pi[2:] + pi[:2])
    p.write_text("\n".join(lines) + "\n")
    r = check(d, "-f -R 0", ["cube"], ["cubesyn"])
    assert "cube_bits 5 " in r, r
    r = check(d, quick, ["cube"], ["cubesyn", "randomsyn"])
    assert random_starts(r, quick) == ["cubesyn"], r
    decoder(p)
    check(d, "-f -R 0", ["decoder"], ["muxsyn"])
    r = check(d, quick, ["decoder"], ["muxsyn", "randomsyn"])
    assert random_starts(r, quick)[0] == "muxsyn", r
    # A pair of XORs with a shared PI does not necessarily have any saving.
    p.write_text(".model q\n.inputs a b c\n.outputs y z\n.names a b y\n10 1\n01 1\n"
                 ".names a c z\n10 1\n01 1\n.end\n")
    r = check(d, quick, ["xor"], ["xorwin", "randomsyn"])
    assert random_starts(r, quick) == ["input"] and "structsyn trial dc2 " not in r, r
    (d / "stale.aig").write_bytes((d / "out.aig").read_bytes())
    p.write_text(".model g\n.inputs a b\n.outputs y\n.names a b y\n11 1\n.end\n")
    check(d, "-R 0", ["general"], ["dc2"])
    r = check(d, quick, ["general"], ["randomsyn"])
    assert re.findall(r"structsyn trial (\S+)", r) == ["randomsyn"], r
    assert random_starts(r, quick) == ["input"], r
    r = run(d, "read_aiger stale.aig; strash; &get -n; read_blif graph.blif; "
               "structsyn -R 0; structsyn -R 0; print_stats; &put; print_stats")
    assert r.count("structsyn winner input ") == 2 and stats(r) == [(1,1),(1,1)], r
    p.write_text(".model g\n.inputs a\n.outputs y\n.names a y\n1 1\n.end\n")
    check(d, "-f -R 0", ["general"], [])
    check(d, quick, ["general"], [])
    assert "requires a flat" in run(d, "structsyn", True)
    assert "usage: structsyn" in run(d, "structsyn -T -2", True)
    p.write_text(".model g\n.inputs a\n.outputs y\n.latch a y 0\n.end\n")
    assert "requires a flat" in run(d, "read_blif graph.blif; structsyn", True)
    print("PASS plan, depth, fallback, repeat, no inputs, bad arguments, sequential rejection")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="abc_structsyn_") as work:
        exercise(Path(work))

