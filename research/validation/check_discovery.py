"""Audit the immutable candidate and reject deliberately corrupted copies."""
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
MODEL = REPO / "research/lean/Research/Model"
AUDIT = HERE / "CheckDiscovery.lean"


def main():
    subprocess.run(["lake", "build", "Research.Model.FrozenPrograms", "Research.Model.FrozenLab",
                    "Research.Model.FrozenCycles", "Research.Model.FrozenMotor",
                    "Research.Model.FrozenCode", "Research.Model.FrozenGraph"], cwd=REPO, check=True)
    subprocess.run(["lake", "env", "lean", AUDIT], cwd=REPO, check=True)
    # Test the mutations in memory only. Compile the exact unmodified
    # concatenation first to exclude path and import errors.
    verify((MODEL / "FrozenPrograms.lean").read_text(), AUDIT, [
        ("reference", "", ""),
        ("quantity", "state + y", "state + 1"),
        ("inference", "(A → B) ∧ (B → C)", "(A → B) ∧ (C → B)"),
        ("algorithm", "state < item", "item < state"),
        ("pipeline", "quantity xy.1 xy.2", "quantity xy.1 xy.1"),
        ("conjecture", "quantity a (b + c)", "quantity a (b + b)"),
    ])
    sessions = (MODEL / "FrozenLab.lean").read_text() + (MODEL / "FrozenCycles.lean").read_text()
    sessions += (MODEL / "FrozenMotor.lean").read_text()
    # In the standalone module "stacks" is a normal identifier. In the
    # concatenated test Mathlib is already imported and reserves this token.
    sessions = sessions.replace("def stacks ", "def «stacks» ")
    verify(sessions, HERE / "CheckLab.lean", [
        ("lab reference", "", ""),
        ("motor word", "([0, 4], [([0, 4], 9),", "([0, 4], [([0, 5], 9),"),
        ("motor cost", "([0, 4], [([0, 4], 9),", "([0, 4], [([0, 4], 19),"),
        ("staircase", "state + (item + y)", "state + (item + 1)"),
        ("operation word", ", [5, 5, 0, 5, 3, 5], 8⟩", ", [5, 5, 1, 5, 3, 5], 8⟩"),
        ("probe result", "def observed : Nat := 2", "def observed : Nat := 3"),
    ])

    coding = HERE / "CheckCoding.lean"
    source = coding.read_text().split("import Research.Model.FrozenCode\n", 1)[1]
    check_cases("import Research.Model.Discovery\n", (MODEL / "FrozenCode.lean").read_text(),
                source, [
                    ("coding reference", "", ""),
                    ("wrong suffix", "if 0 < state then state else 0",
                     "if 0 < state then 0 else state"),
                    ("wrong spread", "pure (a - b)", "pure (a + b)"),
                    ("wrong patch", "item - first", "first - item"),
                    ("wrong gauge", "Int := (state - item)", "Int := (item - state)"),
                ])

    graph = (HERE / "CheckGraph.lean").read_text().split("import Research.Model.FrozenGraph\n", 1)[1]
    loop = "import Research.Model.FiniteLoop\n"
    definitions = (MODEL / "FrozenGraph.lean").read_text().split(loop, 1)[1]
    check_cases(loop, definitions, graph, [
        ("graph reference", "", ""),
        ("broken clause", "(m, p.2) ∈ b", "(p.2, m) ∈ b"),
        ("wrong extension", "(clause0 e s)", "(clause0 e e)"),
        ("wrong projection", "(p.2, p.1) ∈ a", "(p.1, p.2) ∈ a"),
        ("excess builds", "∩ (task2_0 e l r)", "∪ (task2_0 e l r)"),
    ])


def verify(definitions, audit, cases):
    ring = "import Mathlib.Tactic.Ring\n"
    suite = audit.read_text().split(ring, 1)[1]
    check_cases(ring, definitions, suite, cases)


def check_cases(imports, definitions, suite, cases):
    source = imports + definitions + suite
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
