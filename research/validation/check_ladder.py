"""Recompute LR-0080 from complete tables, without importing the experiment."""
import csv
import gzip
from functools import reduce
from operator import or_
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
ARMS = tuple(base + end for base in ("standard", "protect", "practice")
             for end in ("", "_b", "_c", "_d")) + ("frozen", "again", "random")


def require(ok, key):
    if not ok:
        raise ValueError(f"Mismatch at {key}")


def load(path, fields):
    with gzip.open(path, "rt", encoding="utf-8") as file:
        rows = {}
        for row in csv.DictReader(file):
            key = tuple(row[field] for field in fields)
            if "seed" in row:
                label = "-".join(row[k] for k in ("group", "seed", "family", "arm"))
                require(label == row["id"], (path, key, "metadata"))
            require(key not in rows, (path, key))
            rows[key] = row
        return rows


def collapse(x):
    return reduce(or_, ((x >> (256 * i)) & ((1 << 256) - 1) for i in range(16)))


def check_session(ident, code, steps, values):
    history, blocked = 0, [0] * 4
    for t, trial in enumerate(values):
        key = ident, code, str(t)
        row = steps[key]
        active = [x for record in trial for x in record[:2]]
        counts = dict(silent=active.count(0), recruited=sum(x.bit_count() for x in active))
        if t in range(1, 5):
            blocked[t-1] = history
        history |= reduce(or_, active)
        for i, (clean, omit, gained, retained) in enumerate(trial):
            shared = clean & omit
            for j, (a, b, _, _) in enumerate(trial):
                if i != j:
                    shared &= ~(a | b)
            for letter, x in zip("grsx", (gained, retained, retained & ~blocked[i], shared)):
                counts[letter + str(i)] = x.bit_count()

        def joint(letter, size):
            return int(size > 0 and t >= size and all(counts[letter + str(i)] for i in range(size)))

        k = min(t, 4)
        counts.update(joint=joint("r", k), strict=joint("s", k), untrained_allowed=joint("x", k),
                      kept_ab=joint("r", 2), kept_abc=joint("r", 3))
        for field, expected in counts.items():
            require(int(row[field]) == expected, (key, field))


def series(folder, offset):
    runs = load(folder / "runs.csv.gz", ["id"])
    steps = load(folder / "steps.csv.gz", ["id", "code", "step"])
    masks = load(folder / "masks.csv.gz", ["id", "code", "step", "item"])
    require((len(runs), len(steps), len(masks)) == (480, 5760, 23040), folder)
    for seed in range(80001 + offset, 80009 + offset):
        for family in range(8101 + offset, 8105 + offset):
            base = f"{folder.name}-{seed}-{family}-"
            anchor = runs[(base + "standard",)]
            ports = int(anchor["ports"], 16)
            require(ports.bit_count() == 64 and 0 <= ports < 2**256, base)
            records = {}
            for arm in ARMS:
                ident = base + arm
                run = runs[(ident,)]
                require(all(run[k] == anchor[k] for k in ("initial", "prefix0", "ports")), ident)
                rule, _, alternate = arm.partition("_")
                for code, width in (("cell", 256), ("time", 4096)):
                    def get(t, i):
                        row = masks[ident, code, str(t), str(i)]
                        return tuple(int(row[k], 16) for k in ("clean", "omit", "gained", "retained"))
                    values = [[get(t, i) for i in range(4)] for t in range(6)]
                    records[arm, code] = values
                    if alternate:
                        stop = "abcd".index(alternate)
                        for t in range(stop + 1):
                            field = f"prefix{t}"
                            require(run[field] == runs[(base + rule,)][field], (ident, field))
                            require(values[t] == records[rule, code][t], (ident, code, t))
                    for t, trial in enumerate(values):
                        for i, row in enumerate(trial):
                            for j, x in enumerate(row[:2]):
                                if code == "cell":
                                    require(not (ports & x), (ident, t, i, j))
                                else:
                                    require(collapse(x) == records[arm, "cell"][t][i][j],
                                            (ident, t, i, j, "time"))
                    check_session(ident, code, steps, values)
                    yield " ".join(map(str, [width] + [x for trial in values for row in trial for x in row]))


def main():
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else (
        ROOT.parent / "NERVA_Modell/research/experience_ladder/results")
    for group, offset in (("one", 0), ("two", 10)):
        payload = "\n".join(series(root / group, offset)) + "\n"
        print(group, "480 sessions, 5760 summaries and paired prefixes passed", flush=True)
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                        "research/validation/ReplayLadder.lean"],
                       cwd=ROOT, input=payload, text=True, check=True)


if __name__ == "__main__":
    main()
