# Wann eine Vorhersage die erste Motorwahl bestimmt

Bei zwei vorbereiteten Motorwegen kann bereits eine kleine Differenz der zugestellten Beiträge einen großen Vorsprung im ersten Quorum erzeugen. Das [Lean-Modell](../lean/Research/ActionChoice/BalancedMotor.lean) bestimmt die Bedingungen dafür. Im [diagnostischen Blender-Replay](https://github.com/SirGator/NERVA_Modell/blob/f6b436db23cad6748b3f323b47ec95cb09cb8771/research/action_effect/active_blender/debian_viewport/parallax/PROSPECTIVE_COMPARISON.md) änderte eine vertauschte Erwerbsbindung bei drei der vier bereits bekannten Bildpräfixe die Wahl. Das vierte führte in beiden Armen zu Warten.

## Vom einzelnen Impuls zur Entscheidung

Jedes Ereignis trägt eine eigene Kennung. `Research.ActionChoice.MotorInput.packetMass` summiert alle bis einschließlich des Stichtags zugestellten Beiträge mit einer gemeinsamen zeitlichen Gewichtung. Der Betrag eines Beitrags ist seine bereits räumlich gedämpfte Stärke. Frühere Schwellenübertritte, Rücksetzungen und Änderungen der Empfänglichkeit sind im betrachteten Intervall ausgeschlossen.

1. `matched_cancel` beweist, dass sich einander zugeordnete erregende und hemmende Beiträge bei gleicher Stärke und Ankunftszeit aufheben. Jedes Paar darf einen anderen Zeitpunkt haben. Die verbliebenen Antriebe bestimmen die Differenz.
2. Für den motorischen Vergleich spiegelt jeder Weg seine Erregung als betragsgleiche Hemmung an den anderen Empfänger. Sind die beiden zugestellten Erregungssummen L und R, erhalten die Empfänger die Nettoantriebe L−R und R−L. Diese Spiegelung ist eine Annahme. Verschiedene Ereignisse desselben Weges dürfen verschieden stark sein.
3. Beide Empfänger haben dieselbe strikt positive Restschwelle θ. Die Schwelle berücksichtigt einen etwaigen gemeinsamen Ausgangszustand. `exclusive` schließt gleichzeitiges Erreichen beider Schwellen aus. Nach `winner_iff` gewinnt der erste Weg streng genau bei L−R ≥ θ. Bei θ = 0 wäre bei gleicher Erregung beides gleichzeitig schwellenwirksam.
4. Ein Weg mit frühem Schwellenübertritt erreicht sein erstes Quorum zur Zeit E, sonst zur späteren Zeit F. Beide Wege sind vorbereitet und haben dieselben Zeiten. Bei einem verlangten Vorsprung p mit 0 < p ≤ F−E ist die Wahl des ersten Weges äquivalent zu seinem strengen Sieg (`selection_iff`). Nach `wait_iff` wartet die Auslese genau bei |L−R| < θ. Auf der Grenze genügt Gleichheit zur Auslösung.

Der Beweis verwendet die [passive Eingangsrechnung](../lean/Research/ActionChoice/MotorInput.lean), die [Monotonie bei unveränderten Ankunftszeiten](../lean/Research/ActionChoice/QuorumInterference.lean) und den [strengen Gewinner](../lean/Research/ActionChoice/OpponentArbitration.lean). Er setzt weder ein Lernverfahren noch die semantische Richtigkeit einer Bewegung voraus.

## Zählen und Messen

Bei **exakt gleicher zugestellter Stärke 0,125** aller gleichzeitig eintreffenden Impulse und θ = 0,18 reichen zwei Impulse Vorsprung aus und sind notwendig (`equal_strength_iff`). Für unterschiedliche Stärken gilt stattdessen eine Intervallschranke. Bei n Impulsen im selben Zeitschritt, zeitlicher Gewichtung 1 für neu eintreffende Beiträge und Stärke zwischen a und b liegt die Summe zwischen n·a und n·b (`batch_bounds`). Erreicht selbst die Differenz aus Untergrenze der favorisierten Seite und Obergrenze des Gegners θ, folgt ein sicherer Vorsprung (`robust_winner`).

Die [zwölf Lean-Prüffälle](../validation/CheckBalancedMotor.lean) verwenden unter anderem die vorgegebenen Ereigniszahlen des Replays und die **angenommene** Bandbreite 0,120 bis 0,125. Schon 22 Beiträge zu 0,120 gegenüber 20 zu 0,125 ergeben nur 0,140 Differenz. Zwei Impulse mehr garantieren in diesem Bereich also keinen Sieg.

| Prüfpräfix | Impulse P0 / P1 | Sichere Aussage im Intervallmodell | Gemessene Summe P0 − P1 | Erste Wahl, ursprünglich / vertauscht |
|---|---:|---|---:|---|
| Nah links, rechter Anschlag | 25 / 33 | P1 führt um mindestens 0,835 | −0,974862 | 1 / 0 |
| Nah links, linker Anschlag | 29 / 25 | P0 führt um mindestens 0,355 | +0,497137 | 0 / 1 |
| Nah rechts, rechter Anschlag | 26 / 33 | P1 führt um mindestens 0,710 | −0,853314 | 1 / 0 |
| Nah rechts, linker Anschlag | 28 / 28 | Betrag höchstens 0,140 | +0,004691 | Warten / Warten |

Die Messwerte sind aus dem [archivierten nativen Lauf](https://github.com/SirGator/NERVA_Modell/blob/f6b436db23cad6748b3f323b47ec95cb09cb8771/research/action_effect/active_blender/debian_viewport/parallax/step_confirmation/results/prospective_balanced.json) entnommen. Die Differenz ist für die ursprüngliche Bindung angegeben. Beim Tauschen kehrte sich ihr Vorzeichen um. Die vier Bildpräfixe sind Diagnosefälle. Die Identität der erwarteten Wirkung wurde nur außen bewertet.

Im Archiv stimmen die Erregungssummen des einen vorbereiteten Ports und die Hemmungssummen des anderen exakt überein. Das wurde in den vier Bedingungen mit je vier Präfixen und jeweils intaktem und unterbrochenem Weg geprüft. Die 32 Auswertungen sind abhängige Vergleiche. Die gespeicherten Summen erlauben eine Prüfung der Intervallgrenzen der Gesamtladung, aber keine direkte Prüfung jedes Einzelkontakts. Die [Rust-Verschaltung](https://github.com/SirGator/NERVA_Modell/blob/42a3c5aa8d2fb35fa8c436d13a6830713a459467/research/action_effect/active_blender/local_motion/parallax_forecast/src/prospective_motor.rs) sieht einen gemeinsamen Eingang bei 20.400 µs, E = 22.000 µs, F = 38.000 µs und p = 50 µs vor. Alle 32 archivierten Wahlen stimmen mit der Modellentscheidung bei θ = 0,18 überein.

## Wann die zeitliche Annahme entscheidend wird

- `late_cross_false_lead` betrachtet zwei Impulse je Seite. Gelangen beide Beiträge auf einem der zwei Hemmwege einen Zeitschritt zu spät zum Empfänger, beträgt sein momentaner Überschuss 0,250. Der andere Empfänger sieht null. Mit synchroner Zustellung hätten beide gewartet.
- `one_late_below_packet` zeigt den Grenzfall eines einzelnen verspäteten Hemmimpulses. Dafür muss ein einzelner erregender Beitrag die verbleibende Schwelle erreichen. Bei 0,125 und der vollen Schwelle 0,18 ist das ausgeschlossen.
- `batch_eq` und `raw_order_reversal` vergleichen zwei frühe mit vier einen Zeitschritt später eintreffenden Beiträgen. Im passiven Modell gewinnt am ersten Stichtag die erste Seite und am zweiten die zweite. Die Rechnung vergleicht zwei Stichtage getrennt. Sie beschreibt keine nachträgliche Aufhebung einer bereits ausgelösten Handlung.

Die Gegenbeispiele sind konstruierte Verläufe. Im Archiv wurde kein solcher Laufzeitfehler nachgewiesen. Der Vergleich mit dem ursprünglichen Motorpfad änderte Erregungsstärke, Hemmung und Schwelle gemeinsam. Er isoliert die Wirkung der Hemmung daher nicht. Die Sätze erklären weder den Erwerb der Vorhersagen noch selbstständige Navigation, Generalisierung oder Stabilität im fortlaufenden Betrieb.

## Wiederholen

Ab dem Wurzelverzeichnis von NERVA_Math werden Modul und Modelltests mit strengen Warnungen geprüft.

```bash
lake build Research.ActionChoice.BalancedMotor
lake env lean -DwarningAsError=true research/lean/Research/ActionChoice/BalancedMotor.lean
lake env lean -DwarningAsError=true research/validation/CheckBalancedMotor.lean
```

Der folgende Beobachter liest ausschließlich die Datei `prospective_balanced.json` aus dem oben verlinkten Modellstand. Er ist unabhängig vom Lean-Build und von der nativen Motorentscheidung.

```python
import json
from pathlib import Path

archive = json.loads(Path("prospective_balanced.json").read_text())
checked = 0
for arm in archive["arms"].values():
    for case in arm["cases"]:
        for condition in ("intact", "cut"):
            probe = case[condition]
            left, right = probe["readiness_input"][:2]
            for own, rival in ((left, right), (right, left)):
                n = own["excitatory_arrivals"]
                assert n == rival["inhibitory_arrivals"]
                assert own["excitation"] == rival["inhibition"]
                assert 0.120 * n <= own["excitation"] <= 0.125 * n
            delta = left["excitation"] - right["excitation"]
            assert probe["action"] == (0 if delta >= 0.18 else 1 if delta <= -0.18 else "wait")
            checked += 1
assert checked == 32
```
