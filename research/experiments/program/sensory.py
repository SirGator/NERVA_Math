"""E-39 D. Fork the E-14 checkpoint for matched sensor loss and reversal trials."""
import argparse
from copy import deepcopy
from dataclasses import asdict
from hashlib import sha256
import json
from pathlib import Path
import platform
import shutil
import sys
import tempfile

# The E-14 launcher copies this file to /opt/nerva/debian_continuity.py.
HERE = Path(__file__).resolve().parent
EXPERIMENTS = HERE if (HERE / "tissue_specialization.py").is_file() else HERE.parent
sys.path.insert(0, str(EXPERIMENTS))
from intrinsic_synapse import directional_evidence, update_weight
from overlapping_cues import FULL_PAIRS, Network, PROBES, Receiver, WINDOWS
from tissue_specialization import DELAYS, SWAPPED_DELAYS, evaluate, present, train

ROOT = EXPERIMENTS.parent.parent.parent
CHECKPOINT = ROOT / ".nerva-runs/e14-debian-with-checkpoint/midpoint.json"
ARCHIVE = (ROOT / "stuff/Messungen/Beobachtung/20261212/DebianEntwicklung"
           / "Kontinuitaet-20261214-fortgesetzt")
START_SHA = "b9e8af44036851be0788e908f9e713d1a6bf52d7fdd20973140c959f9ddb207f"
PROTOCOL = "E39-D-1"
# One window spends six presentations in either arm. No state resets at boundaries.
PHASES = (
    ("gap", 256, DELAYS),
    ("restored", 1024, DELAYS),
    ("reversal", 1024, SWAPPED_DELAYS),
    ("return", 1024, DELAYS),
)
ARMS = ("cycle_skip", "cycle_zero", "active_skip", "active_zero", "frozen")


def snapshot(tissues, windows):
    value = {"schema": 1, "windows": windows, "tissues": [asdict(t) for t in tissues]}
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def initial_bytes():
    if CHECKPOINT.is_file():
        data = CHECKPOINT.read_bytes()
    else:
        tissues = Network.from_rest(), Network.from_rest()
        train(tissues, DELAYS, windows=3 * WINDOWS)
        data = snapshot(tissues, 3 * WINDOWS)
    if sha256(data).hexdigest() != START_SHA:
        raise ValueError("E-14 midpoint does not match the recorded checkpoint")
    return data


def load_start(data):
    if sha256(data).hexdigest() != START_SHA:
        raise ValueError("E-14 midpoint checksum mismatch")
    saved = json.loads(data)
    return tuple(Network([Receiver(**r) for r in t["receivers"]], t["weights"])
                 for t in saved["tissues"])


def run_arm(initial, arm):
    """Only historical sensor errors enter selection. Probe labels are read offline."""
    tissues = deepcopy(initial)
    scores = [0.0] * len(FULL_PAIRS)
    last_seen = [-1] * len(FULL_PAIRS)
    result = {}
    step = 0
    for name, windows, assignment in PHASES:
        before = deepcopy([t.weights for t in tissues])
        actions = [0] * len(FULL_PAIRS)
        curve = []
        for window in range(1, windows + 1):
            for _ in FULL_PAIRS:
                if not arm.startswith("active"):
                    action = step % len(FULL_PAIRS)
                elif step % 3 == 0:
                    action = last_seen.index(min(last_seen))
                else:
                    action = max(range(len(scores)), key=lambda a: (scores[a], -last_seen[a]))
                actions[action] += 1
                last_seen[action] = step
                step += 1
                cues = FULL_PAIRS[action]
                error = 0.0
                for tissue, delay in zip(tissues, assignment, strict=True):
                    magnitudes = tissue.magnitudes()
                    # The receptor still receives the drive. During the gap no
                    # reference sample reaches plasticity or the action selector.
                    pred, observed = present(tissue, cues, magnitudes, delay if name != "gap" else None)
                    if arm == "frozen" or (name == "gap" and arm.endswith("skip")):
                        continue
                    for row, (u, y) in enumerate(zip(pred, observed, strict=True)):
                        error += abs(y - u)
                        for cue in cues:
                            weight = tissue.weights[row][cue]
                            evidence = directional_evidence(u, magnitudes[row][cue], y)
                            tissue.weights[row][cue] = update_weight(weight, evidence, 0.25 / len(FULL_PAIRS))
                if name != "gap":
                    scores[action] = error
            if window & (window - 1) == 0:
                curve.append([window, evaluate(tissues, assignment)[0]])
        drift = max(abs(a - b) for old, tissue in zip(before, tissues, strict=True)
                    for left, right in zip(old, tissue.weights, strict=True)
                    for a, b in zip(left, right, strict=True))
        result[name] = {
            "joint": curve[-1][1], "max_weight_drift": drift,
            "first_full_sample": next((n for n, hits in curve if hits == len(PROBES)), None),
            "curve": curve, "selection_counts": actions,
        }
    return {"phases": result, "presentations": step,
            "end_sha256": sha256(snapshot(tissues, 3 * WINDOWS + step // len(FULL_PAIRS))).hexdigest()}


def study(data):
    initial = load_start(data)
    return {
        "protocol": PROTOCOL, "os": platform.freedesktop_os_release()["PRETTY_NAME"],
        "kernel": platform.release(), "checkpoint": sha256(data).hexdigest(),
        "initial_joint": evaluate(initial, DELAYS)[0], "probes": len(PROBES),
        "arms": {arm: run_arm(initial, arm) for arm in ARMS},
    }


def desktop_reference(root):
    """Audit the paired H275 desktop history, separately from the numerical guest."""
    if not root.exists():
        return {"status": "archive_unavailable"}
    audit = (root / "audit.json").read_bytes()
    digest = sha256(audit).hexdigest()
    replay = json.loads((root / "replay.json").read_bytes())
    if replay["depends_on"] != digest or digest != "a81c8468033af975fe9b9a9b1343f1686e84d80169ef1d5494a8b8a2b85fbca6":
        raise ValueError("H275 archived audit hash mismatch")
    chain = replay["results"]
    if [r["trial"] for r in chain] != [5, 6, 7] or any(
        x["end"] != y["start"] for x, y in zip(chain, chain[1:])
    ):
        raise ValueError("H275 discontinuous replay record")
    trials = json.loads(audit)["results"]
    arms = [[t for t in trials if t["group"] == g] for g in ("reset", "carry")]
    if len(arms[0]) != 4 or any(
        (x["question"], x["pair"]) != (y["question"], y["pair"])
        for x, y in zip(*arms, strict=True)
    ):
        raise ValueError("H275 trial pairing mismatch")
    return {
        "status": "historical_desktop_audit", "audit_sha256": digest,
        "linked_replay_windows": sum(r["windows"] for r in chain),
        "reset_passed": [t["passed"] for t in arms[0]],
        "carry_passed": [t["passed"] for t in arms[1]],
    }


def live(output, data):
    from run_debian_continuity import PAYLOAD_FILES, run_debian
    with tempfile.TemporaryDirectory(prefix="nerva-e39-d-") as tmp:
        source = Path(tmp)
        for name in PAYLOAD_FILES:
            script = Path(__file__) if name == "debian_continuity.py" else EXPERIMENTS / name
            shutil.copyfile(script, source / name)
        checkpoint = source / "start.json"
        checkpoint.write_bytes(data)
        return run_debian(output, timeout=240, source=source, checkpoint=checkpoint)


def report(result, source, archive):
    if (result["protocol"] != PROTOCOL or result["checkpoint"] != START_SHA
            or set(result["arms"]) != set(ARMS) or result["probes"] != len(PROBES)):
        raise ValueError("unexpected study or checkpoint")
    if source != "local" and "Debian GNU/Linux 13" not in result["os"]:
        raise ValueError("expected Debian 13 guest")
    budget = sum(n for _, n, _ in PHASES) * len(FULL_PAIRS)
    summary = {"initial_joint": result["initial_joint"], "probes": len(PROBES),
               "presentations_per_arm": budget, "joint_by_phase": {}, "reversal_windows": {}}
    for arm in ARMS:
        row = result["arms"][arm]
        phases = row["phases"]
        if row["presentations"] != budget:
            raise ValueError("presentation budget mismatch")
        for name, windows, _ in PHASES:
            p = phases[name]
            counts = p["selection_counts"]
            curve = p["curve"]
            if (len(counts) != len(FULL_PAIRS) or min(counts) < 0
                    or sum(counts) != windows * len(FULL_PAIRS)
                    or [n for n, _ in curve] != [1 << i for i in range(windows.bit_length())]
                    or not all(0 <= hits <= len(PROBES) for _, hits in curve)
                    or curve[-1] != [windows, p["joint"]]
                    or next((n for n, hits in curve if hits == len(PROBES)), None)
                    != p["first_full_sample"]):
                raise ValueError("inconsistent action or probe counts")
        summary["joint_by_phase"][arm] = {n: phases[n]["joint"] for n, _, _ in PHASES}
        summary["reversal_windows"][arm] = phases["reversal"]["first_full_sample"]
    return {
        "track": "D", "status": "ok",
        "source": {"mode": source, "os": result["os"], "kernel": result["kernel"],
                   "checkpoint_sha256": START_SHA, "protocol": PROTOCOL},
        "summary": summary, "arms": result["arms"], "desktop_reference": desktop_reference(archive),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--live", action="store_true", help="boot an isolated Debian 13 Live guest")
    mode.add_argument("--guest-result", type=Path, help="result.json from an earlier E-39-D guest run")
    mode.add_argument("--guest-resume", type=Path, help=argparse.SUPPRESS)
    parser.add_argument("--output", type=Path, help=argparse.SUPPRESS)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    args = parser.parse_args()
    if args.guest_resume:
        if platform.freedesktop_os_release().get("VERSION_ID") != "13":
            raise ValueError("guest requires Debian 13")
        result = study(args.guest_resume.read_bytes())
        print("NERVA_E14_RESULT", json.dumps(result, separators=(",", ":"), allow_nan=False), flush=True)
        return
    if args.out is None:
        parser.error("--out is required")
    args.out.parent.mkdir(parents=True, exist_ok=True)
    if args.live:
        mode = "debian_live"
        result = live(args.out.with_suffix(".guest").resolve(), initial_bytes())
    elif args.guest_result:
        mode = "debian_archive"
        result = json.loads(args.guest_result.read_bytes())
        console = args.guest_result.with_name("serial.log")
        if console.is_file():
            from run_debian_continuity import read_result
            if result != read_result(console):
                raise ValueError("stored guest result differs from the serial console")
    else:
        mode = "local"
        result = study(initial_bytes())
    document = report(result, mode, args.archive)
    args.out.write_text(json.dumps(document, sort_keys=True, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
