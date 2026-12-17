"""Compare bestsyn branches against standalone ABC processes without any abc.rc."""

from pathlib import Path
import os
import random
import re
import subprocess
import tempfile

ABC = os.environ.get("ABC", str(Path(__file__).resolve().parents[1] / "abc"))
if os.path.sep in ABC:
    ABC = str(Path(ABC).resolve())
if not __debug__:
    raise RuntimeError("Checks require Python without -O")


def generate(path):
    rng = random.Random(1706)
    pi = [f"in{i}" for i in range(14)]
    po = [f"out{i}" for i in range(7)]
    data = [".model parity", ".inputs " + " ".join(pi), ".outputs " + " ".join(po)]
    columns = [rng.sample(range(7), 3) for _ in pi]
    for i, out in enumerate(po):
        row = [pin for pin, mask in zip(pi, columns) if i in mask]
        rng.shuffle(row)
        node = row.pop()
        for j, pin in enumerate(row):
            label = f"internal{i}_{j}"
            data += [f".names {node} {pin} {label}", "10 1", "01 1"]
            node = label
        data += [f".names {node} {out}", f"{i%2} 1"]
    path.write_text("\n".join(data + [".end", ""]))


def run(d, cmd):
    p = subprocess.run(
        [ABC, "-s", "-c", cmd], cwd=d, capture_output=True, text=True, timeout=75
    )
    log = p.stdout + p.stderr
    assert not p.returncode and "cmd error" not in log and "failed" not in log, log
    return log


def stats(log):
    return [
        (int(a), int(b))
        for a, b in re.findall(r"\band\s*=\s*(\d+)\s+lev\s*=\s*(\d+)", log)
    ]


def exercise(d):
    generate(d / "case.blif")
    prefix = "read_blif case.blif; strash; print_stats; "
    # At zero rounds even balance would be observable on this unbalanced design.
    dry = run(d, prefix + "randomsyn -R 0; print_stats")
    first, last = stats(dry)
    assert first == last and "Baseline" not in dry, dry
    assert (
        tuple(
            map(
                int,
                re.search(
                    r"randomsyn input: And =\s*(\d+)\s+Lev =\s*(\d+)", dry
                ).groups(),
            )
        )
        == first
    ), dry
    a = "-N 0 -R 1 -G 2 -S 22"
    flows = {
        "xorwin": "&get -n; &xorwin -f; &put",
        "cubesyn": "cubesyn -f",
        "muxsyn": "muxsyn",
        "dc2": "dc2",
        "randomsyn": "randomsyn " + a,
        "baseline": "dch; balance; dc2; balance",
    }
    independent = {"input": first}
    for name, flow in flows.items():
        log = run(d, prefix + flow + "; print_stats")
        before, after = stats(log)
        assert before == first, log
        independent[name] = after
    for enable in (False, True):
        cmd = "bestsyn -f -v " + a + (" -b" if enable else "")
        log = run(
            d,
            prefix
            + cmd
            + "; print_stats; write_aiger -s best.aig; &put; print_stats; cec case.blif best.aig",
        )
        valid = {k: v for k, v in independent.items() if enable or k != "baseline"}
        expected = min(valid, key=valid.get)
        lines = re.findall(r"^bestsyn start (\w+)\s+AND (\d+)\s+lev (\d+)", log, re.M)
        assert [k for k, *_ in lines] == list(valid)[1:], log
        assert all((int(n), int(l)) == first for _, n, l in lines), log
        scores = {
            k: (int(n), int(l))
            for k, n, l in re.findall(
                r"^bestsyn (\w+)\s+AND (\d+)\s+lev (\d+)", log, re.M
            )
        }
        assert scores == valid, (scores, valid, log)
        assert f"bestsyn winner {expected} " in log and stats(log) == [
            first,
            valid[expected],
            valid[expected],
        ], log
        assert "Networks are equivalent" in log, log
        print("PASS", cmd, expected, valid)
    # A tie retains the input and a second invocation must not inherit stale GIA state.
    (d / "tie.blif").write_text(
        ".model tiny\n.inputs a b\n.outputs y\n.names a b y\n11 1\n.end\n"
    )
    log = run(
        d,
        "read_blif case.blif; strash; &get -n; read_blif tie.blif; bestsyn -f -R 0; bestsyn -f -R 0; &put; print_stats",
    )
    assert log.count("bestsyn winner input ") == 2 and stats(log) == [(1, 1)], log
    print("PASS tie, repeated invocation, stale GIA replacement")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="bestsyn_") as d:
        exercise(Path(d))
