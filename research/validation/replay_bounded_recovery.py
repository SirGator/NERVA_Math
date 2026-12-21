"""Compare the Lean policy with each controlled arm of the published VM trial."""

import argparse
import gzip
import json
import subprocess
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    recordings = json.loads(gzip.decompress(args.archive.read_bytes()))
    root = Path(__file__).resolve().parents[2]
    oracle = ["lake", "env", "lean", "-DwarningAsError=true", "--run",
              "research/validation/ReplayBoundedRecovery.lean"]
    for session in recordings["sessions"]:
        rows = [row for row in session["records"] if row["arm"] == "recovery"]
        if [row["proposal"]["opportunity"] for row in rows] != list(range(1, 49)):
            raise ValueError(f'{session["seed"]}: incomplete live trajectory')
        lines = []
        for row in rows:
            outcome = row["outcome"]
            actual = outcome["event"].get("hid", "wait")
            if actual != outcome["action"] or actual != row["feedback"]["motor"]:
                raise ValueError(f'{session["seed"]}: physical motor acknowledgment differs')
            flag = int(bool(row["feedback"]["observations"]))
            lines.append(f'{row["proposal"]["action"]} {actual} {flag}\n')
        report = subprocess.check_output(oracle, cwd=root, input="".join(lines), text=True)
        print(f'{session["seed"]}: {report.strip()}')


if __name__ == "__main__":
    main()
