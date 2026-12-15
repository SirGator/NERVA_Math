"""LR-0084. Exact contact fixtures only. No experiment labels or simulator calls."""
from fractions import Fraction
from pathlib import Path
import random
import subprocess

ROOT = Path(__file__).resolve().parents[2]
CMD = ["lake", "env", "lean", "-DwarningAsError=true", "--run",
       "research/validation/ReplayLocalDynamics.lean"]


def fixtures():
    yield 0, []
    yield 1, []
    yield 2_000, [(2_000, 500), (-1_000, 500)]
    yield 2_000, [(2_000, 0), (-1_000, 0)]
    yield 0, [(1_000, 0), (-1_000, 0), (0, 1_000)]
    yield 1, [(1, 1), (1, 0)]
    yield 2, [(0, 99), (-1, 99), (1, 99)]
    rng = random.Random(84001)
    for n in (1, 2, 4, 8, 16, 32, 64):
        for _ in range(32):
            row = [(rng.randint(-820_000, 820_000), rng.randint(0, 130_000)) for _ in range(n)]
            total = sum(abs(w) for w, _ in row)
            minimum = sum(min(abs(w), r) for w, r in row)
            for budget in (minimum, rng.randint(minimum, total), total, total + 1):
                yield budget, row


def verify(budget, row, response):
    factor, mass, *new = map(Fraction, response.split())
    before = sum(abs(w) for w, _ in row)
    if mass != min(budget, before) or sum(map(abs, new)) != mass:
        raise ValueError("Mass mismatch")
    if not 0 <= factor <= 1 or (before <= budget and factor != 1):
        raise ValueError("Invalid scale")
    for (weight, request), after in zip(row, new, strict=True):
        low, high = min(request, abs(weight)), abs(weight)
        if after * weight < 0 or not low <= abs(after) <= high:
            raise ValueError("Contact sign, floor or proposal changed illegally")
        if high > low and (abs(after)-low)/(high-low) != factor:
            raise ValueError("Nonproportional reduction")


def main():
    records = list(fixtures())
    lines = [" ".join(map(str, [budget] + [v for pair in row for v in pair]))
             for budget, row in records]
    # The final case deliberately requests more protected mass than is available.
    trial = subprocess.run(CMD, cwd=ROOT, input="\n".join(lines + ["1 1 1 -1 1"])+"\n",
                           capture_output=True, text=True, check=False)
    if trial.returncode == 0 or f"Record {len(records)+1}, Reserves exceed budget" not in trial.stderr:
        raise ValueError(f"Unexpected rejection behavior: {trial.stderr}")
    for (budget, row), response in zip(records, trial.stdout.splitlines(), strict=True):
        verify(budget, row, response)
    print(f"LR-0084 checked {len(records)} contact lists and rejected one infeasible reserve")


if __name__ == "__main__":
    main()
