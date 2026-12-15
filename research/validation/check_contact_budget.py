"""LR-0084. Compare the sibling checkout's Rust contact tests and rational Lean replay."""
from fractions import Fraction
from hashlib import sha256
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
NERVA = ROOT.parent / "NERVA"
FIXTURE = NERVA / "tests/contact_budget.rs"
SOURCE = NERVA / "src/framework/budget.rs"


def rust_records(tmp):
    # No optional features or dependencies. The source checkout remains read-only.
    library = tmp / "libnerva.rlib"
    subprocess.run(["rustc", "--edition=2024", "--crate-name=nerva", "--crate-type=rlib",
                    NERVA / "src/lib.rs", "-o", library], cwd=tmp, check=True)
    env = dict(os.environ, BUDGET_FIXTURE=str(FIXTURE))
    flags = ["rustc", "--edition=2024", "--extern", f"nerva={library}"]
    subprocess.run([*flags, "--test", FIXTURE, "-o", tmp / "original"], cwd=tmp, check=True)
    subprocess.run([tmp / "original"], cwd=tmp, check=True)
    harness = Path(__file__).with_name("contact_budget_probe.rs").resolve()
    subprocess.run([*flags, harness, "-o", tmp / "probe"], cwd=tmp, env=env, check=True)
    output = subprocess.check_output([tmp / "probe"], cwd=tmp, text=True)
    records = {}
    for line in output.splitlines():
        _, label, *row = line.split()
        if label in records:
            raise ValueError(f"duplicate {label}")
        records[label] = tuple(Fraction(float(w)) for w in row)
    return records


def main():
    for path in (SOURCE, FIXTURE):
        print(path.name, sha256(path.read_bytes()).hexdigest(), flush=True)
    with TemporaryDirectory() as tmp:
        measured = rust_records(Path(tmp))
    # Common unit 1/1000 of a weight. Incoming contact 2 has inhibitory polarity.
    cases = {f"cap{i}": f"{10*i} 1000 0 500 0" for i in range(151)}
    cases.update(incoming="750 1000 0 -500 0", kept="1125 1000 625 500 625",
                 zero="0 -500 0", empty="0", before="1500 1000 0 500 0",
                 grown="1500 1000 0 500 0 500 0", fixed="500 250 250 250 250")
    if measured.keys() != cases.keys():
        raise ValueError("Unexpected Rust case IDs")
    # The final rejection mirrors the disabled + nonplastic contacts from neuron 3.
    payload = "\n".join([*cases.values(), "490 250 250 250 250"]) + "\n"
    check = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                            "research/validation/ReplayLocalDynamics.lean"],
                           cwd=ROOT, input=payload, capture_output=True, text=True)
    if not check.returncode or f"Record {len(cases)+1}, Reserves exceed budget" not in check.stderr:
        raise ValueError(f"Unexpected rejection behavior: {check.stderr}")
    exact = 0
    worst = Fraction(0)
    for label, output in zip(cases, check.stdout.splitlines(), strict=True):
        _, total, *values = map(Fraction, output.split())
        actual = measured[label]
        expected = tuple(v/1000 for v in values)
        error = total/1000 - sum(map(abs, actual))
        if not 0 <= error < Fraction(2, 10_000_000):
            raise ValueError(f"Mass error {label}, {error}")
        if label.startswith("cap"):
            if any(not 0 <= x <= y for x, y in zip(actual, expected, strict=True)):
                raise ValueError(f"Unexpected cap rounding {label}")
            exact += actual == expected
            worst = max(worst, error)
        elif actual != expected:
            raise ValueError(f"Expected {expected}, observed {actual}, case {label}")
    print(f"LR-0084 Rust/Lean: 7 exact special rows, 151 caps ({exact} exact), "
          f"max mass deficit {float(worst):.12g}, one matching rejection")


if __name__ == "__main__":
    main()
