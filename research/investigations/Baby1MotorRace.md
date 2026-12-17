# Baby-1 · Früheste motorische Gegenhemmung

Baby-1 liest den zweiten Spike einer anderen Zelle derselben
Motorgruppe als Quorum aus. Ein Spike vor diesem Quorum
kann die gruppeneigene Hemmzelle bereits anregen. Die
Ankunftszeit frischer Gegenhemmung ist deshalb bezogen
auf den frühesten Spike, der zur Auslösung beiträgt.

## Vergleich mit der Rivalenfrist

Sei \(q\) das erste Quorum, \(s\) der auslösende Motorzeitpunkt
oder eine Untergrenze dafür und \(g\) der Abstand bis zu einem
möglichen Rivalenquorum. Für eine Hemmung über die beiden
Kanten mit Laufzeiten \(d_1\) und \(d_2\) muss gelten

\[
d_1 + d_2 \le (q - s) + g.
\]

`may_arrive_by_iff` und `quorum_deadline_iff` beweisen die
Schranke. Die Umkehrung beschreibt die zeitliche Möglichkeit
im Laufzeitmodell. Der native Inhibitor kann später auslösen
oder stumm bleiben. In NERVA werden Eingänge mit gleicher
Zeitmarke vor der Spikekontrolle gemeinsam verarbeitet. Eine
hemmende Ankunft exakt an der Frist kann daher beitragen.

Die Basislaufzeiten 210 und 180 µs erlauben eine von einem
Motorereignis neu ausgelöste Wirkung frühestens nach 390 µs.
Die gekürzten Laufzeiten 20 und 20 µs ergeben 40 µs. Bei
einem Motorvorlauf von 350 µs lässt ein Quorumabstand von
50 µs selbst dem Basisweg Zeit. Der Quorumabstand bleibt
als Maß für gleichzeitige Rekrutierung brauchbar. Für die
Ursache braucht es die Zeitmarken der Motor-, Inhibitor- und
Ankunftsereignisse. Früher eingetroffene Hemmung und
ausstehende Ankünfte aus früheren Erregungswellen können
den Wettlauf ebenfalls beeinflussen.

## Schwelle bei einer einzelnen Ankunft aus Ruhe

Bei Ruhepotential null, fester Schwelle und passiver
Integration genügt ein einzelner positiver Puls von 0,58
bei Schwelle 1,0 zu keinem Zeitpunkt für eine Entladung.
`single_passive_pulse_quiet` deckt die unmittelbare Ankunft
und jeden späteren Abklingfaktor bis eins ab. Bei Schwelle
0,55 reicht dieselbe Ankunft aus Ruhe nach Ende der
Refraktärzeit. Residualer Input und veränderliche Schwellen
sind gesonderte Zustandsgrößen des nativen Experiments.
[Lean-Modell](../lean/Research/ActionChoice/MotorRace.lean) ·
[Modelltests](../validation/CheckMotorRace.lean) ·
[Versuchsplan in NERVA_Modell](https://github.com/SirGator/NERVA_Modell/blob/main/research/baby1_native/competition/PLAN.md)

Die [ergänzende Untersuchung der Ankunftspakete](Baby1MotorInput.md)
prüft die Schwellreserve bei rechtzeitig wirksamer Hemmung und die
Trennung von afferenter Dosis und Ankunftszeiten.
