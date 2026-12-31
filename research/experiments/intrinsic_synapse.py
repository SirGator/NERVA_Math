"""E-9: deterministic one-synapse experiment, using only the standard library."""
from math import isclose


def synaptic_magnitude(weight):
    return 0.125 + 0.75 * weight


def directional_evidence(potential, contribution, observation):
    return 2 * contribution * (observation - potential)


def update_weight(weight, evidence, gain=0.25):
    target = float(evidence > 0)
    return weight + gain * min(1.0, abs(evidence)) * (target - weight)


def mean_evidence(weight, samples):
    """Samples contain baseline potential, signed input and delayed observation."""
    magnitude = synaptic_magnitude(weight)
    scores = []
    for baseline, signal, observation in samples:
        contribution = magnitude * signal
        potential = baseline + contribution
        scores.append(directional_evidence(potential, contribution, observation))
    return sum(scores) / len(scores)


def run(label, initial, samples, windows, expected_direction, expected_end):
    weight = initial
    for _ in range(windows):
        mean = mean_evidence(weight, samples)
        updated = update_weight(weight, mean)
        assert 0.0 <= updated <= 1.0, (label, updated)
        assert expected_direction * (updated - weight) >= 0.0, (label, weight, updated)
        weight = updated
    assert isclose(weight, expected_end, rel_tol=0.0, abs_tol=0.001), (label, weight)
    print(f"{label}: {initial:.6f} -> {weight:.6f}; Evidenz am Ende {mean_evidence(weight, samples):+.6f}")
    return weight


def main():
    associated = [(0.0, 1.0, 0.5), (0.0, -1.0, -0.5)]
    shuffled = [(0.0, signal, observation)
                for signal in (-1.0, 1.0) for observation in (-0.5, 0.5)]
    balanced = [(0.0, 1.0, 0.25), (0.0, 1.0, 0.75)]
    assert mean_evidence(0.5, balanced) == 0.0
    run("Ausgeglichene Evidenz", 0.5, balanced, 512, 0, 0.5)
    learned = run("Assoziation ab Untergrenze", 0.0, associated, 512, 1, 0.5)
    run("Assoziation ab Obergrenze", 1.0, associated, 512, -1, 0.5)
    weakened = run("Durchmischte Beobachtungen", learned, shuffled, 1024, -1, 0.0)
    run("Erneute Assoziation", weakened, associated, 512, 1, 0.5)


if __name__ == "__main__":
    main()
