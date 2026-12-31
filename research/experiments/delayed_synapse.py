"""E-10: local delayed credit in a two-neuron circuit."""
from dataclasses import dataclass
from math import isclose
from statistics import mean

from intrinsic_synapse import directional_evidence, synaptic_magnitude, update_weight


LEAK = 0.75
TOLERANCE = 0.001
ROUNDOFF = 1e-12
CUE = (1, 0, 0, 0)
PAIRED = (0.0, 0.5, 0.0, 0.0)
SHIFTED = (0.0, 0.0, 0.5, 0.0)


@dataclass(frozen=True)
class Sample:
    membrane: float
    innovation: float
    contribution: float

    @property
    def residual(self):
        return self.innovation - self.contribution


@dataclass
class Circuit:
    weight: float
    presynaptic_membrane: float = 0.0
    postsynaptic_membrane: float = 0.0
    leak: float = LEAK

    def tick(self, cue, direct_drive):
        cue_potential = self.leak * self.presynaptic_membrane + cue
        spike = cue_potential >= 1.0
        self.presynaptic_membrane = 0.0 if spike else cue_potential

        retained = self.leak * self.postsynaptic_membrane
        contribution = synaptic_magnitude(self.weight) * spike
        self.postsynaptic_membrane = retained + contribution + direct_drive
        return Sample(
            self.postsynaptic_membrane,
            self.postsynaptic_membrane - retained,
            contribution,
        )


def window_evidence(samples):
    return mean(
        directional_evidence(current.innovation, current.contribution, following.residual)
        for current, following in zip(samples[:-1], samples[1:], strict=True)
    )


def train(circuit, drives, windows, target, gain=0.25):
    initial = circuit.weight
    for _ in range(windows):
        samples = [circuit.tick(cue, drive) for cue, drive in zip(CUE, drives, strict=True)]
        updated = update_weight(circuit.weight, window_evidence(samples), gain)
        assert 0.0 <= updated <= 1.0, updated
        lower = min(circuit.weight, target)
        upper = max(circuit.weight, target)
        assert lower - ROUNDOFF <= updated <= upper + ROUNDOFF, (circuit.weight, updated)
        circuit.weight = updated
    assert isclose(circuit.weight, target, rel_tol=0.0, abs_tol=TOLERANCE), circuit.weight
    return initial, circuit.weight


def forecast_error(weight):
    circuit = Circuit(weight)
    errors = []
    for gap in (1, 3, 5):
        for _ in range(gap):
            circuit.tick(cue=0, direct_drive=0)
        cue = circuit.tick(cue=1, direct_drive=0)
        following = circuit.tick(cue=0, direct_drive=0.5)
        errors.append((following.residual - cue.innovation) ** 2)

    # Control omission of both the cue and the direct drive during retained activity.
    no_cue = circuit.tick(cue=0, direct_drive=0)
    no_drive = circuit.tick(cue=0, direct_drive=0)
    assert abs(no_cue.innovation) <= ROUNDOFF, no_cue
    assert abs(no_drive.residual) <= ROUNDOFF, no_drive
    return mean(errors)


def omission_control(weight):
    circuit = Circuit(weight)
    cue = circuit.tick(cue=1, direct_drive=0)
    following = circuit.tick(cue=0, direct_drive=0)
    assert isclose(cue.innovation, 0.5, rel_tol=0.0, abs_tol=TOLERANCE), cue
    assert abs(following.residual) <= ROUNDOFF, following
    return cue.innovation, following.residual


def burst_control():
    circuit = Circuit(0.25)
    first = circuit.tick(cue=1, direct_drive=0)
    following = circuit.tick(cue=1, direct_drive=0)
    raw = directional_evidence(first.innovation, first.contribution, following.membrane)
    corrected = directional_evidence(first.innovation, first.contribution, following.residual)
    assert raw > 0.0 > corrected, (raw, corrected)
    assert abs(following.residual) <= ROUNDOFF, following
    return raw, corrected


def main():
    for initial in (0.0, 1.0):
        start, end = train(Circuit(initial), PAIRED, 1024, target=0.5)
        print(f"Gepaart ab Grenze: {start:.6f} -> {end:.6f}")

    paired, shifted, frozen = (Circuit(0.25) for _ in range(3))
    for label, circuit, drives, windows, target, gain in (
        ("Gepaart", paired, PAIRED, 3072, 0.5, 0.25),
        ("Verschoben", shifted, SHIFTED, 3072, 0.0, 0.25),
        ("Eingefroren", frozen, PAIRED, 3072, 0.25, 0.0),
    ):
        start, end = train(circuit, drives, windows, target, gain)
        print(f"{label}: {start:.6f} -> {end:.6f}")
    assert frozen.weight == 0.25

    paired_error, shifted_error, frozen_error = (
        forecast_error(circuit.weight) for circuit in (paired, shifted, frozen)
    )
    assert paired_error < frozen_error < shifted_error
    print(
        f"Vorhersagefehler (MSE): gepaart {paired_error:.9f},"
        f" eingefroren {frozen_error:.9f}, verschoben {shifted_error:.9f}"
    )
    prediction, observation = omission_control(paired.weight)
    print(f"Cue ohne Folgereiz: Vorhersage {prediction:.6f}, gemessen {observation:.6f}")

    start, end = train(shifted, PAIRED, 1024, target=0.5)
    print(f"Erneut gepaart: {start:.6f} -> {end:.6f}")
    raw, corrected = burst_control()
    print(f"Zwei Spikes ohne direkten Reiz: roh {raw:+.9f}, korrigiert {corrected:+.9f}")


if __name__ == "__main__":
    main()
