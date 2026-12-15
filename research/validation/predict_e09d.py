"""Fixed prediction from trained weights. Reads no E09d observation file."""

import argparse
import csv
import hashlib
import io
from pathlib import Path

from check_e09c import band, require

GAPS = (1300, 2700)
CASES = [(seed, first) for seed in range(1201, 1233) for first in (0, 1)]


def predict(source):
    weights = {}
    with source.open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream):
            key = int(row["seed"]), int(row["first"])
            require(key not in weights, f"duplicate case {key}")
            weights[key] = [float(row[f"end_{j}"]) for j in range(4)]
    require(sorted(weights) == CASES, "unexpected cases")
    data = io.StringIO(newline="")
    writer = csv.writer(data, lineterminator="\n")
    writer.writerow(["seed", "first", *(f"gap_{gap}" for gap in GAPS)])
    for key in CASES:
        lo, hi = band(weights[key])
        writer.writerow([*key, *(int(lo <= gap <= hi) for gap in GAPS)])
    return data.getvalue().encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weights", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    output = predict(args.weights)
    with args.destination.open("xb") as file:
        file.write(output)
    print(hashlib.sha256(output).hexdigest())
