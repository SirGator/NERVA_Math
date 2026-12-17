# Baby-1 · Wann ein doppeltes Motorquorum bestehen bleibt

Im Umlernversuch behielten zwölf Netzstarts die ursprüngliche
Ziel-Aktions-Zuordnung bei weiterer chronologischer Erfahrung. Im
Umkehrarm erreichten nach 24 und 48 vertauschten Blöcken alle 24
A/B-Proben beide Quoren, jeweils mit acht entladenden Zellen pro Gruppe.
Nach 48 weiteren Blöcken mit der ursprünglichen Zuordnung blieb dieser
Zustand bestehen. Die jeweils sechsten verschiedenen Zellen beider
Gruppen entluden sich in diesen Proben im selben Simulationsschritt.
Die externe Auslese enthielt sich. Die Spuren erfassen Erwerb und
Wiederherstellung im fortgesetzten Zustand bei zwei bekannten
Zielimpulsfolgen.
[Umlernversuch](https://github.com/SirGator/NERVA_Modell/tree/d8f7154/research/action_effect/debian_goal_choice/reversal) ·
[Probeentscheidungen](https://github.com/SirGator/NERVA_Modell/blob/d8f7154/research/action_effect/debian_goal_choice/reversal/results/checkpoints.csv)

## Bedingtes Modell

Für ein festes Ziel und zwei festgelegte Motorgruppen beschreibt die
Schwellreserve je Zelle ihre Unterstützung abzüglich der wirksamen
Schwelle. Die Rekrutierungsmenge enthält alle Zellen mit Reserve
größer oder gleich null. Die Auslese verlangt ein exklusives Quorum.
`Research.ActionChoice.QuorumInterference.dual_persists` zeigt, dass
zwei erreichte Quoren bei punktweise nicht abnehmenden Reserven
gleichzeitig bestehen bleiben. Unter dieser Voraussetzung bleibt
die Enthaltung auch bei weiteren ursprünglichen Paarungen bestehen.

Eine hinreichende Voraussetzung dafür folgt aus
`Research.ActionChoice.QuorumInterference.packet_mass_monotone`.
Eine feste Liste von Ankünften mit nichtnegativen Restfaktoren
liefert bei punktweise größerer Paketstärke mindestens dieselbe
integrierte Unterstützung am betrachteten Zeitpunkt. Für die
Schwellreserve müssen zusätzlich Vorzustand, übrige Beiträge und
Schwelle erhalten sein. Die Aussagen über endliche Mengen gelten
auch für eine feste Menge zugelassener Zeitpunkte, sobald die
Reserve pro Zelle ihr Maximum über dieses Fenster beschreibt. Neue
Ankunftszeiten, inhibitorische Plastizität und Refraktärität können
die benötigte Ordnung der Reserven verändern.
[Paketmodell](Baby1MotorInput.md)

## Mindestens drei bisherige Rivalenzellen müssen ausfallen

`Research.ActionChoice.QuorumInterference.quorum_loss_bound` liefert
für k ursprünglich rekrutierte Zellen und ein Quorum q die untere
Schranke k + 1 − q für die Zahl der Zellen, die unter die Schwelle
fallen müssen, damit dieses Quorum verschwindet. Für die gemessenen
acht Stimmen und das Quorum sechs sind es mindestens drei bisherige
Rivalenzellen pro Zielprobe. Wenn keine vorher unbeteiligten Zellen
derselben Gruppe neu rekrutiert werden, genügt dieser Verlust auch.
Die andere Gruppe muss für eine exklusive Wahl weiterhin mindestens
sechs Stimmen liefern. Die [Modelltests](../validation/CheckQuorumInterference.lean)
prüfen den Fall 8 → 5 und die Persistenz bei gleicher oder stärkerer
Unterstützung.

Das abgestimmte Ausgangsbudget verringerte doppelte Quoren, ließ
jedoch bei zwölf von zwölf Starts bereits im ersten Erwerb die
Motorgruppe für B stumm. Damit prüfte dieser Eingriff den Zielkonflikt
zwischen Dämpfung und Ersterwerb. Die native Studie exportiert Spikes
und Änderungszähler. Eine punktweise Monotonie der Schwellreserven
wurde im Rust-Gewebe nicht geprüft.
[Budgetvergleich](https://github.com/SirGator/NERVA_Modell/tree/d8f7154/research/action_effect/debian_goal_choice/budget) ·
[Lean-Modell](../lean/Research/ActionChoice/QuorumInterference.lean)

```bash
lake build Research.ActionChoice
lake env lean -DwarningAsError=true research/validation/CheckQuorumInterference.lean
```
