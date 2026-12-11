"""Audit the immutable candidate and reject deliberately corrupted copies."""
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
CANDIDATE = REPO / "research/lean/Research/Model/FrozenPrograms.lean"
AUDIT = HERE / "CheckDiscovery.lean"


def main():
    subprocess.run(["lake", "build", "Research.Model.FrozenPrograms"], cwd=REPO, check=True)
    subprocess.run(["lake", "env", "lean", AUDIT], cwd=REPO, check=True)
    # Test the mutations in memory only. Compile the exact unmodified
    # concatenation first to exclude path and import errors.
    definitions = CANDIDATE.read_text()
    suite = AUDIT.read_text().split("import Mathlib.Tactic.Ring\n", 1)[1]
    source = "import Mathlib.Tactic.Ring\n" + definitions + suite
    cases = [
        ("reference", "", ""),
        ("quantity", "state + y", "state + 1"),
        ("inference", "(A → B) ∧ (B → C)", "(A → B) ∧ (C → B)"),
        ("algorithm", "state < item", "item < state"),
        ("pipeline", "quantity xy.1 xy.2", "quantity xy.1 xy.1"),
        ("conjecture", "quantity a (b + c)", "quantity a (b + b)"),
    ]
    for name, old, new in cases:
        if old and definitions.count(old) != 1:
            raise ValueError(f"mutation target changed: {name}")
        trial = source.replace(old, new, 1) if old else source
        proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=REPO,
                              input=trial, text=True, capture_output=True)
        passed = proc.returncode == 0
        if passed != (not old) or (not passed and "error" not in proc.stdout):
            raise RuntimeError(f"{name}: {proc.stdout} {proc.stderr}")
        print(name, "verified" if passed else "rejected")


if __name__ == "__main__":
    main()
