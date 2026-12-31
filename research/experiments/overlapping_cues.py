"""E-12: learn overlapping binary cues with a local delayed signal."""
from dataclasses import dataclass
from itertools import combinations
from math import sqrt

from intrinsic_synapse import directional_evidence, synaptic_magnitude, update_weight


FEATURES = tuple(range(4))
ROLES = (2, 0, 3, 1)
RETURN_GAINS = (1 / 8, -1 / 8, 1 / 8, -1 / 8)
LEAK = 1 / 4
RELAY_THRESHOLD = 1 / 5
READOUT_THRESHOLD = 5 / 8
WINDOWS = 4096
FULL_PAIRS = tuple(combinations(FEATURES, 2))
COUPLED_PAIRS = ((0, 1), (2, 3)) * 3
PROBES = tuple(cues for size in (0, 1, 3, 4) for cues in combinations(FEATURES, size))
TARGETS = tuple(tuple(11 / 16 if role == cue else 3 / 16 for cue in FEATURES) for role in ROLES)
TOLERANCE = 0.01


@dataclass
class Receiver:
    return_gain: float
    membrane: float = 0.0
    relay_spike: bool = False

    def tick(self, contribution, drive, interrupt_return=False):
        retained = LEAK * self.membrane
        feedback = 0.0 if interrupt_return else self.return_gain * self.relay_spike
        self.membrane = retained + contribution + drive + feedback
        self.relay_spike = not self.relay_spike and self.membrane >= RELAY_THRESHOLD
        return self.membrane - retained


@dataclass
class Network:
    receivers: list
    weights: list

    @classmethod
    def from_rest(cls):
        return cls(
            [Receiver(gain) for gain in RETURN_GAINS],
            [[0.25 for _ in FEATURES] for _ in ROLES],
        )

    def presentation(self, cues, magnitudes, interrupt_return):
        """Each unit cue drive emits a spike at onset; quiet cues emit none."""
        assert all(not receiver.relay_spike for receiver in self.receivers)
        innovations = tuple(
            receiver.tick(sum(row[cue] for cue in cues), 0.0)
            for receiver, row in zip(self.receivers, magnitudes, strict=True)
        )
        observations = tuple(
            receiver.tick(0.0, sum(targets[cue] for cue in cues), interrupt_return)
            for receiver, targets in zip(self.receivers, TARGETS, strict=True)
        )
        for receiver in self.receivers:
            for _ in range(6):
                receiver.tick(0.0, 0.0)
        return innovations, observations

    def magnitudes(self):
        return [[synaptic_magnitude(weight) for weight in row] for row in self.weights]


def learn(presentations, interrupt_return, gain=0.25):
    network = Network.from_rest()
    for _ in range(WINDOWS):
        magnitudes = network.magnitudes()
        scores = [[0.0 for _ in FEATURES] for _ in ROLES]
        for cues in presentations:
            innovations, observations = network.presentation(cues, magnitudes, interrupt_return)
            for row, (innovation, observation) in enumerate(
                zip(innovations, observations, strict=True)
            ):
                for cue in cues:
                    scores[row][cue] += directional_evidence(
                        innovation, magnitudes[row][cue], observation
                    )
        network.weights = [
            [
                update_weight(weight, total / len(presentations), gain)
                for weight, total in zip(weights, totals, strict=True)
            ]
            for weights, totals in zip(network.weights, scores, strict=True)
        ]
        assert all(0.0 <= weight <= 1.0 for row in network.weights for weight in row)
    return network


def evaluate(network):
    magnitudes = network.magnitudes()
    evaluation_errors = []
    errors = []
    for cues in PROBES:
        innovations, _ = network.presentation(cues, magnitudes, interrupt_return=False)
        found = [
            role
            for role, value in zip(ROLES, innovations, strict=True)
            if value >= READOUT_THRESHOLD
        ]
        if sorted(found) != list(cues):
            evaluation_errors.append((cues, tuple(sorted(found))))
        errors.extend(
            (value - sum(targets[cue] for cue in cues)) ** 2
            for value, targets in zip(innovations, TARGETS, strict=True)
        )
    max_gain_error = max(
        abs(actual - target)
        for magnitudes_row, targets in zip(magnitudes, TARGETS, strict=True)
        for actual, target in zip(magnitudes_row, targets, strict=True)
    )
    return evaluation_errors, sqrt(sum(errors) / len(errors)), max_gain_error


def main():
    for label, presentations, cut, gain in (
        ("Vollständig überlagert", FULL_PAIRS, True, 0.25),
        ("Rücklauf aktiv", FULL_PAIRS, False, 0.25),
        ("Fest gekoppelt", COUPLED_PAIRS, True, 0.25),
        ("Eingefroren", FULL_PAIRS, True, 0.0),
    ):
        circuit = learn(presentations, interrupt_return=cut, gain=gain)
        errors, rmse, max_gain_error = evaluate(circuit)
        print(
            f"{label}: {len(PROBES) - len(errors)}/{len(PROBES)}, RMSE {rmse:.3g},"
            f" maximaler Beitragsfehler {max_gain_error:.3g}"
        )
        if presentations == FULL_PAIRS and cut and gain > 0.0:
            assert not errors, errors
            assert max_gain_error <= TOLERANCE, max_gain_error
        else:
            assert errors

        if presentations == COUPLED_PAIRS:
            assert all(row[0] == row[1] and row[2] == row[3] for row in circuit.weights)
        if gain == 0.0:
            assert all(weight == 0.25 for row in circuit.weights for weight in row)


if __name__ == "__main__":
    main()
