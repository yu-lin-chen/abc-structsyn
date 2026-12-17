"""Independent smoke tests for the optional ABC commands. Run with ABC=/path/to/abc."""

from pathlib import Path
import tempfile, random, subprocess, os, re

abc = os.environ.get("ABC", str(Path(__file__).resolve().parents[1] / "abc"))
if os.path.sep in abc:
    abc = str(Path(abc).resolve())
if not __debug__:
    raise RuntimeError("Run the test without -O to keep checks enabled.")


def write_cube(p):
    rng = random.Random(112)
    n = 24
    out = 13
    pi = [f"i{j}" for j in range(n)]
    po = [f"q{j}" for j in range(out)]
    s = [".model offset", ".inputs " + " ".join(pi), ".outputs " + " ".join(po)]
    for j in range(out):
        if j == out - 1:
            s.append(".names " + po[j])
            continue
        s.append(".names " + " ".join(pi + [po[j]]))
        for a in range(32):
            if (j + a) % 6 == 2:
                continue
            x = ["-"] * n
            x[2:7] = f"{a:05b}"
            for b in (7, 8, 9):
                x[b] = str((a >> (b - 7)) & 1)
            for b in rng.sample(range(10, n), 3):
                x[b] = str(rng.randrange(2))
            s.append("".join(x) + " 1")
    p.write_text("\n".join(s + [".end", ""]))


def write_xor(p, even=False, n=15):
    rng = random.Random(232)
    m = 8
    pi = [f"i{j}" for j in range(n)]
    po = [f"q{j}" for j in range(m)]
    s = [
        ".model mixed",
        ".inputs " + " ".join(pi + ["ctrl"]),
        ".outputs " + " ".join(po),
    ]
    rows = [[] for _ in po]
    for i in range(n):
        for j in rng.sample(range(m), (2 if even and i == 0 else rng.choice([3, 5]))):
            rows[j].append(i)
    for j, row in enumerate(rows):
        rng.shuffle(row)
        v = pi[row[0]]
        for k, b in enumerate(row[1:]):
            name = f"x{j}_{k}"
            s += [
                ".names " + v + " " + pi[b] + " " + name,
                "00 1" if k == 1 else "01 1",
                "11 1" if k == 1 else "10 1",
            ]
            v = name
        s += [".names " + v + " ctrl " + po[j], "11 1" if j % 2 else "01 1"]
    p.write_text("\n".join(s + [".end", ""]))


def exercise(cwd, file, cmd, sentinel, relation="same"):
    data = f"read_blif {file}.blif; strash; print_stats; {cmd}; print_stats; write_aiger -s trial.aig; cec -T 30 {file}.blif trial.aig"
    r = subprocess.run(
        [abc, "-s", "-c", data], cwd=cwd, text=True, capture_output=True, timeout=100
    )
    text = r.stdout + r.stderr
    counts = [int(a) for a in re.findall(r"\band\s*=\s*(\d+)", text)]
    assert (
        not r.returncode
        and "Networks are equivalent" in text
        and sentinel in text
        and len(counts) == 2
    ), text
    assert (
        counts[0] == counts[1]
        if relation == "same"
        else counts[0] > counts[1] if relation == "better" else counts[0] >= counts[1]
    ), text
    print("PASS", file, cmd, counts)
    return text


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="abc_struct_") as d:
        wd = Path(d)
        write_cube(wd / "cube.blif")
        write_xor(wd / "mixed.blif")
        write_xor(wd / "even.blif", True)
        exercise(
            wd, "cube", "cubesyn -A 2 -K 5 -f -v", "exact cofactors verified", "better"
        )
        exercise(
            wd,
            "cube",
            "&get -n; &cubesyn -A 2 -K 5 -p -f -v; &put",
            "exact cofactors verified",
            "better",
        )
        exercise(wd, "cube", "cubesyn -A 2 -K 5 -D 1 -f -v", "unchanged")
        exercise(wd, "cube", "cubesyn -v", "unchanged")
        exercise(wd, "mixed", "cubesyn -v", "unchanged")
        exercise(
            wd,
            "mixed",
            "&get -n; &xorwin -g -R 35 -v; &put",
            "GF(2) verified",
            "better",
        )
        exercise(
            wd, "mixed", "&get -n; &xorwin -g -D 1 -R 0 -v; &put", "kept input AIG"
        )
        exercise(
            wd,
            "even",
            "&get -n; &xorwin -g -R 0 -v; &put",
            "trying classic dictionaries",
            "any",
        )

        # Both profiles score the completed AIG. Full search must retain
        # both fast candidates even if the refined plan is worse.
        profiles = {}
        for args in ("-f", "-g -R 0", "", "-g", "-R 35"):
            log = exercise(
                wd, "mixed", "&get -n; &xorwin " + args + " -v; &put",
                "trying classic dictionaries", "better"
            )
            assert "trying greedy" in log
            assert ("trying refined" in log) == (args not in ("-f", "-g -R 0"))
            scores = [
                (int(a), int(l))
                for a,l in re.findall(r"candidate AND (\d+), levels (\d+)", log)
            ]
            final = re.findall(r"\band\s*=\s*(\d+)\s+lev\s*=\s*(\d+)", log)[-1]
            profiles[args] = tuple(map(int, final))
            assert scores and min(scores) == profiles[args], log
        assert profiles["-f"] == profiles["-g -R 0"]
        assert profiles[""] == profiles["-g"] <= profiles["-f"]
        assert profiles["-R 35"] <= profiles["-f"]
        exercise(wd, "mixed", "&get -n; &xorwin -f -D 1 -v; &put", "kept input AIG")
        exercise(wd, "even", "&get -n; &xorwin -f -v; &put", "trying classic dictionaries", "any")
        # Reject contradictory budgets rather than silently starting slow refinement.
        for flags in ("-R 5 -f", "-f -R 5"):
            result = subprocess.run(
                [abc, "-s", "-c", "read_blif mixed.blif; strash; &get -n; &xorwin " + flags],
                cwd=wd, text=True, capture_output=True, timeout=15
            )
            assert "-f skips refinement" in result.stdout + result.stderr
        print("PASS fast/full selection, compatibility and conflicting flags")
