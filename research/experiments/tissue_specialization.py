"""E-13: two tissues learn from different delays in the same stimulus."""
from copy import deepcopy

from intrinsic_synapse import directional_evidence, update_weight
from overlapping_cues import FEATURES, FULL_PAIRS, Network, PROBES, ROLES, WINDOWS


ROLE_GROUPS = {1: (0, 1), 2: (2, 3)}
DELAYS = (1, 2)
SWAPPED_DELAYS = (2, 1)
EARLY_DELAYS = (1, 1)
BASE_GAIN = 3 / 16
ROLE_GAIN = 13 / 16
READOUT_THRESHOLD = 25 / 32
TOLERANCE = 0.005
TARGETS = {
    delay: tuple(
        tuple(ROLE_GAIN if role == cue and role in roles else BASE_GAIN for cue in FEATURES)
        for role in ROLES
    )
    for delay, roles in ROLE_GROUPS.items()
}


def present(tissue, cues, magnitudes, reference_delay, cut_return=True):
    """Continue both external drive ticks, irrespective of the selected reference."""
    assert all(not receiver.relay_spike for receiver in tissue.receivers)
    predictions = []
    observations = []
    for row, receiver in enumerate(tissue.receivers):
        predictions.append(receiver.tick(sum(magnitudes[row][cue] for cue in cues), 0.0))
        observation = 0.0
        for delay, targets in TARGETS.items():
            drive = sum(targets[row][cue] for cue in cues)
            innovation = receiver.tick(
                0.0, drive, interrupt_return=(cut_return and delay == reference_delay)
            )
            if delay == reference_delay:
                observation = innovation
        observations.append(observation)
        for _ in range(6):
            receiver.tick(0.0, 0.0)
    return predictions, observations


def train(tissues, delays, gain=0.25, shared_weights=False, *, windows=WINDOWS, cut_return=True):
    for _ in range(windows):
        magnitudes = [tissue.magnitudes() for tissue in tissues]
        scores = [[[0.0 for _ in FEATURES] for _ in ROLES] for _ in tissues]

        for cues in FULL_PAIRS:
            for index, (tissue, delay) in enumerate(zip(tissues, delays, strict=True)):
                predictions, observations = present(
                    tissue, cues, magnitudes[index], delay, cut_return
                )
                for row, (prediction, observation) in enumerate(
                    zip(predictions, observations, strict=True)
                ):
                    for cue in cues:
                        scores[index][row][cue] += directional_evidence(
                            prediction, magnitudes[index][row][cue], observation
                        )

        if shared_weights:
            mean_scores = [
                [(left + right) / 2 for left, right in zip(first, second, strict=True)]
                for first, second in zip(*scores, strict=True)
            ]
            scores = [mean_scores for _ in tissues]
        for tissue, means in zip(tissues, scores, strict=True):
            tissue.weights = [
                [
                    update_weight(weight, total / len(FULL_PAIRS), gain)
                    for weight, total in zip(weights, totals, strict=True)
                ]
                for weights, totals in zip(tissue.weights, means, strict=True)
            ]
            assert all(0.0 <= weight <= 1.0 for row in tissue.weights for weight in row)


def paired_squared_error(tissues, delays):
    return sum(
        sum(gains[cue] - targets[cue] for cue in cues) ** 2
        for tissue, delay in zip(tissues, delays, strict=True)
        for gains, targets in zip(tissue.magnitudes(), TARGETS[delay], strict=True)
        for cues in FULL_PAIRS
    )


def evaluate(tissues, delays):
    tissues = deepcopy(tissues)
    magnitudes = [tissue.magnitudes() for tissue in tissues]
    assigned = [0, 0]
    opposite = [0, 0]
    joint = 0
    for cues in PROBES:
        decisions = []
        for index, (tissue, delay) in enumerate(zip(tissues, delays, strict=True)):
            predictions, _ = present(tissue, cues, magnitudes[index], reference_delay=None)
            found = {role for role, value in zip(ROLES, predictions, strict=True)
                     if value >= READOUT_THRESHOLD}
            wanted = set(cues).intersection(ROLE_GROUPS[delay])
            alternative = set(cues).intersection(ROLE_GROUPS[3 - delay])
            decisions.append(found == wanted)
            assigned[index] += found == wanted
            opposite[index] += found == alternative
        joint += all(decisions)

    max_gain_error = max(
        abs(actual - target)
        for tissue_gains, delay in zip(magnitudes, delays, strict=True)
        for actual_row, target_row in zip(tissue_gains, TARGETS[delay], strict=True)
        for actual, target in zip(actual_row, target_row, strict=True)
    )
    return joint, assigned, opposite, max_gain_error


def report(label, result):
    joint, assigned, opposite, max_gain_error = result
    print(
        f"{label}: gemeinsam {joint}/{len(PROBES)},"
        f" eigene Rolle {assigned}, Gegenrolle {opposite},"
        f" maximaler Beitragsfehler {max_gain_error:.3g}"
    )


def main():
    specialist = (Network.from_rest(), Network.from_rest())
    train(specialist, DELAYS)
    original = evaluate(specialist, DELAYS)
    report("Getrennte Plastizität", original)
    joint, assigned, opposite, max_gain_error = original
    assert joint == len(PROBES) and max_gain_error <= TOLERANCE
    assert all(own > other for own, other in zip(assigned, opposite, strict=True))

    tied = (Network.from_rest(), Network.from_rest())
    train(tied, DELAYS, shared_weights=True)
    assert tied[0].weights == tied[1].weights
    tied_result = evaluate(tied, DELAYS)
    report("Gekoppelte Gewichte", tied_result)
    assert tied_result[0] < len(PROBES)
    tied_loss = paired_squared_error(tied, DELAYS)
    floor = len(ROLES) * 3 * (ROLE_GAIN - BASE_GAIN) ** 2 / 2
    assert abs(tied_loss - floor) <= TOLERANCE, (tied_loss, floor)
    print(f"Gekoppelte Gewichte, Paarfehler: {tied_loss:.8f} (Untergrenze {floor:.8f})")

    same_window = (Network.from_rest(), Network.from_rest())
    train(same_window, EARLY_DELAYS)
    assert same_window[0].weights == same_window[1].weights
    assert evaluate(same_window, EARLY_DELAYS)[0] == len(PROBES)
    report("Beide im frühen Messfenster, Prüfung auf beide Rollen", evaluate(same_window, DELAYS))

    frozen = deepcopy(specialist)
    train(specialist, SWAPPED_DELAYS)
    swapped = evaluate(specialist, SWAPPED_DELAYS)
    report("Zeitfenster vertauscht", swapped)
    assert swapped[0] == len(PROBES) and swapped[3] <= TOLERANCE

    train(frozen, SWAPPED_DELAYS, gain=0.0)
    frozen_result = evaluate(frozen, SWAPPED_DELAYS)
    report("Zeitfenster vertauscht, eingefroren", frozen_result)
    assert frozen_result[0] < len(PROBES)
    assert evaluate(frozen, DELAYS)[0] == len(PROBES)


if __name__ == "__main__":
    main()
