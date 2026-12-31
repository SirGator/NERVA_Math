"""E-11: signed recurrent relay and indistinguishable sources of delayed credit."""
from dataclasses import dataclass
from math import isclose

from delayed_synapse import Circuit, ROUNDOFF, TOLERANCE, window_evidence
from intrinsic_synapse import update_weight


LEAK = 1 / 4
RELAY_THRESHOLD = 1 / 4
READOUT_THRESHOLD = 3 / 8
RELAY_STRENGTH = 1 / 2
MEMBRANE_BOUND = (7 / 8 + RELAY_STRENGTH + 1 / 2) / (1 - LEAK)
WINDOWS = 8192
CUE = (1, 0, 0, 0, 0, 0, 0, 0)
NO_DRIVE = (0,) * len(CUE)
EXTERNAL_REPLAY = (0, RELAY_STRENGTH, *NO_DRIVE[2:])


@dataclass
class RelayCircuit:
    core: Circuit
    return_weight: float
    relay_spike: bool = False

    def tick(self, cue, external_drive):
        feedback = self.return_weight * self.relay_spike
        sample = self.core.tick(cue, external_drive + feedback)
        self.relay_spike = not self.relay_spike and sample.membrane >= RELAY_THRESHOLD
        assert abs(sample.membrane) <= MEMBRANE_BOUND + ROUNDOFF, sample
        return sample

    def window(self, drives):
        return [self.tick(cue, drive) for cue, drive in zip(CUE, drives, strict=True)]


def readout_control():
    cases = (
        ("Schwacher Reiz, Weg getrennt", 0.0, (0.0, 0.25), False),
        ("Schwacher Reiz, Erregung", RELAY_STRENGTH, (0.0, 0.25), True),
        ("Gleichzeitiger Reiz, Weg getrennt", 0.0, (0.0, 0.5), True),
        ("Gleichzeitiger Reiz, Hemmung", -RELAY_STRENGTH, (0.0, 0.5), False),
        ("Später Reiz, Hemmung", -RELAY_STRENGTH, (0.0, 0.0, 0.5), True),
    )
    for label, return_weight, drives, expected_readout in cases:
        circuit = RelayCircuit(Circuit(0.25, leak=LEAK), return_weight)
        samples = [
            circuit.tick(cue, drive)
            for cue, drive in zip(CUE[:len(drives)], drives, strict=True)
        ]
        assert all(sample.membrane < READOUT_THRESHOLD for sample in samples[:-1]), (label, samples)
        potential = samples[-1].membrane
        readout = potential >= READOUT_THRESHOLD
        assert readout == expected_readout, (label, potential)
        print(f"{label}: Potenzial {potential:+.6f}, Auslese {int(readout)}")


def learning_control():
    echo = RelayCircuit(Circuit(0.25, leak=LEAK), RELAY_STRENGTH)
    replay = RelayCircuit(Circuit(0.25, leak=LEAK), 0.0)

    for _ in range(WINDOWS):
        echo_samples = echo.window(NO_DRIVE)
        replay_samples = replay.window(EXTERNAL_REPLAY)
        assert echo_samples == replay_samples, (echo_samples, replay_samples)
        assert echo.core.weight == replay.core.weight
        for circuit, samples in ((echo, echo_samples), (replay, replay_samples)):
            weight = circuit.core.weight
            updated = update_weight(weight, window_evidence(samples))
            assert weight - ROUNDOFF <= updated <= 0.5 + ROUNDOFF, updated
            circuit.core.weight = updated
    assert isclose(echo.core.weight, 0.5, rel_tol=0.0, abs_tol=TOLERANCE)
    assert echo.core.weight == replay.core.weight
    print(f"Eigenimpuls und äußerer Reiz: identische Messungen, Gewicht {echo.core.weight:.9f}")

    echo.return_weight = 0.0
    for _ in range(WINDOWS):
        weight = echo.core.weight
        updated = update_weight(weight, window_evidence(echo.window(NO_DRIVE)))
        assert 0.0 <= updated <= weight, updated
        echo.core.weight = updated
    assert echo.core.weight <= TOLERANCE, echo.core.weight
    print(f"Eigenimpuls bei unterbrochenem Weg: Gewicht {echo.core.weight:.9f}")


def main():
    readout_control()
    learning_control()


if __name__ == "__main__":
    main()
