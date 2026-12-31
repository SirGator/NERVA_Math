"""E-14: continued training, restart and reference perturbations inside Debian."""
import argparse
from copy import deepcopy
from dataclasses import asdict
from hashlib import sha256
import json
from pathlib import Path
import platform
import subprocess
import sys
import time

from overlapping_cues import Network, PROBES, Receiver, WINDOWS
from tissue_specialization import DELAYS, SWAPPED_DELAYS, evaluate, train


QUIET_TICKS = 65536
SCHEMA = 1


def write_json(path, value):
    data = json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()
    temporary = path.with_suffix(".tmp")
    temporary.write_bytes(data)
    temporary.replace(path)
    return sha256(data).hexdigest()


def save_checkpoint(path, tissues, windows):
    return write_json(path, {
        "schema": SCHEMA,
        "windows": windows,
        "tissues": [asdict(tissue) for tissue in tissues],
    })


def resume(start, end):
    saved = json.loads(start.read_bytes())
    if saved["schema"] != SCHEMA:
        raise ValueError(f"Unknown checkpoint schema {saved['schema']}")
    tissues = tuple(
        Network([Receiver(**receiver) for receiver in tissue["receivers"]], tissue["weights"])
        for tissue in saved["tissues"]
    )
    for _ in range(2):
        train(tissues, DELAYS)
    return save_checkpoint(end, tissues, saved["windows"] + 2 * WINDOWS)


def measure(results, name, tissues, delays=DELAYS, expected=len(PROBES)):
    joint, roles, opposite, max_error = evaluate(tissues, delays)
    if expected is not None and joint != expected:
        raise AssertionError((name, joint, expected, roles, max_error))
    results[name] = {
        "joint": joint,
        "roles": roles,
        "opposite": opposite,
        "max_gain_error": max_error,
    }


def run(output):
    start_time = time.monotonic()
    output.mkdir()
    results = {}
    tissues = (Network.from_rest(), Network.from_rest())

    train(tissues, DELAYS)
    measure(results, "acquired", tissues)

    for block in (1, 2):
        train(tissues, DELAYS)
        measure(results, f"continued_{block}", tissues)
    midpoint = output / "midpoint.json"
    midpoint_digest = save_checkpoint(midpoint, tissues, 3 * WINDOWS)
    assert any(receiver.membrane for tissue in tissues for receiver in tissue.receivers)

    for block in (3, 4):
        train(tissues, DELAYS)
        measure(results, f"continued_{block}", tissues)
    uninterrupted = output / "uninterrupted.json"
    final_digest = save_checkpoint(uninterrupted, tissues, 5 * WINDOWS)
    resumed = output / "resumed.json"
    subprocess.run(
        [sys.executable, "-B", __file__, "--resume", str(midpoint), str(resumed)],
        check=True,
        timeout=120,
    )
    assert uninterrupted.read_bytes() == resumed.read_bytes()

    prior_weights = tuple(deepcopy(tissue.weights) for tissue in tissues)
    for tissue in tissues:
        for receiver in tissue.receivers:
            for _ in range(QUIET_TICKS):
                receiver.tick(0.0, 0.0)
            assert receiver.membrane == 0.0 and not receiver.relay_spike
    assert prior_weights == tuple(tissue.weights for tissue in tissues)
    measure(results, "after_quiet", tissues)

    frozen = deepcopy(tissues)
    train(tissues, SWAPPED_DELAYS)
    measure(results, "swapped", tissues, SWAPPED_DELAYS)
    measure(results, "swapped_old_roles", tissues, expected=1)
    train(frozen, SWAPPED_DELAYS, gain=0.0)
    measure(results, "frozen_swapped", frozen, SWAPPED_DELAYS, expected=1)
    measure(results, "frozen_old_roles", frozen)

    train(tissues, DELAYS)
    measure(results, "returned", tissues)

    intact = deepcopy(tissues)
    train(tissues, DELAYS, cut_return=False)
    measure(results, "reference_failure", tissues, expected=None)
    failure = results["reference_failure"]
    assert failure["joint"] < len(PROBES), failure
    assert failure["roles"][1] == len(PROBES), failure
    train(intact, DELAYS)
    measure(results, "reference_intact", intact)
    train(tissues, DELAYS)
    measure(results, "reference_restored", tissues)

    return {
        "schema": SCHEMA,
        "os": platform.freedesktop_os_release().get("PRETTY_NAME"),
        "kernel": platform.release(),
        "elapsed_seconds": round(time.monotonic() - start_time, 3),
        "trials_per_probe": len(PROBES),
        "windows_per_block": WINDOWS,
        "quiet_ticks": QUIET_TICKS,
        "continuous_windows": 9 * WINDOWS,
        "continuous_ticks": 9 * WINDOWS * 54 + QUIET_TICKS,
        "midpoint_checkpoint": midpoint.read_text(),
        "midpoint_sha256": midpoint_digest,
        "continued_sha256": final_digest,
        "resume_byte_identical": True,
        "results": results,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--guest", action="store_true")
    mode.add_argument("--guest-resume", type=Path, metavar="CHECKPOINT")
    mode.add_argument("--local", action="store_true")
    mode.add_argument("--resume", nargs=2, type=Path, metavar=("START", "END"))
    parser.add_argument("--output", type=Path)
    arguments = parser.parse_args()
    if arguments.resume:
        resume(*arguments.resume)
        return
    if arguments.output is None:
        parser.error("--output is required for a new run")
    if arguments.guest or arguments.guest_resume:
        distro = platform.freedesktop_os_release()
        if distro.get("ID") != "debian" or distro.get("VERSION_ID") != "13":
            parser.error("Guest execution requires Debian 13")

    if arguments.guest_resume:
        start_time = time.monotonic()
        arguments.output.mkdir()
        checkpoint = arguments.guest_resume
        final_digest = resume(checkpoint, arguments.output / "resumed.json")
        report = {
            "schema": SCHEMA,
            "os": distro.get("PRETTY_NAME"),
            "kernel": platform.release(),
            "elapsed_seconds": round(time.monotonic() - start_time, 3),
            "started_from_sha256": sha256(checkpoint.read_bytes()).hexdigest(),
            "continued_sha256": final_digest,
        }
    else:
        report = run(arguments.output)
    write_json(arguments.output / "result.json", report)
    if arguments.guest or arguments.guest_resume:
        print("NERVA_E14_RESULT", json.dumps(report, sort_keys=True), flush=True)
    else:
        print(json.dumps(report, indent=2, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
