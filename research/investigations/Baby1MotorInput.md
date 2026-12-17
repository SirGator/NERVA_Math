# Baby-1 · Motorische Ankunftspakete und Schwellreserve

In einem gepaarten Fork beginnen die Motorzellen mit
demselben übernommenen Zustand. Für eine einzelne
Zelle und einen festen Entscheidungszeitpunkt q
betrachten wir die neuen, noch ausstehenden Ankünfte.
Ihr Beitrag ist ihre signierte oder als Betrag erfasste
Amplitude multipliziert mit einem passiven Restfaktor
für ihr Alter am Zeitpunkt q. Frühere Ankünfte, die
schon im übernommenen Potential enthalten sind,
werden kein zweites Mal gezählt. Das Modell nimmt an,
dass im betrachteten Intervall kein Reset auftritt und
die zu prüfende Schwelle vorliegt.
[Lean-Modell](../lean/Research/ActionChoice/MotorInput.lean) ·
[Modelltests](../validation/CheckMotorInput.lean)

## Welche Hemmung am Zeitpunkt q wirksam sein kann

`Research.ActionChoice.MotorRace.may_arrive_by_iff` prüft die
früheste mögliche Ankunft über Motorzelle, Hemmzelle und Ziel. In
`Research.ActionChoice.MotorInput.late_packet_zero` trägt ein tatsächlich erst
nach q eintreffendes Paket null zum Potential bei.
`mass_eq_until_deadline` erlaubt beliebige Änderungen
an Paketen, die in beiden Vergleichen verspätet bleiben.
Ein Paket genau bei q gehört zum Entscheidungsbatch.
Bei Restfaktor eins für Alter null summiert
`same_tick_mass` einen solchen Batch im reellen Modell
unabhängig von der Reihenfolge seiner Auflistung.
[Früheste Gegenhemmung](Baby1MotorRace.md)

Sei B der identische verbleibende Vorzustand mit festem
Hintergrund, E die bis q passiv integrierte Erregung,
H die schon verfügbare Hemmung und θ die wirksame
Schwelle einschließlich eines Zusatzes. Nach
`survives_iff` reicht der Antrieb gegen die neue
integrierte Hemmung I genau dann zur Entladung, wenn
`I ≤ B + E − H − θ`. Eine Ankunftszeit allein beantwortet
damit nur, ob I rechtzeitig beitragen kann. Die
Gleichheit an der Grenze reicht in diesem Modell für
eine Entladung. Der native Vergleich muss außerdem
Refraktärität, die tatsächlichen zugestellten
Paketbeträge und die Schwelle im Entscheidungsbatch
berücksichtigen.

## Kontrollierte Änderung der Erregung und ihrer Zeiten

Bei gleicher Paketliste und denselben Zeiten skaliert
ein Gewichtsfaktor die passiv aufsummierte Masse dieser
Liste im selben Verhältnis. Das gilt nach
`mass_scale` auch für ein Viertel der erregenden
Projektion. Die Hemmung kann im wirklichen Gewebe
darauf anders reagieren. Ihre Rückkopplung ist in
diesem Algebraresultat nur dann unverändert, wenn
die jeweilige Rechnung dasselbe Hintergrundsignal
verwendet.

Zwei gleich geladene Folgen können bei veränderten
Zeiten zu verschiedenen Schwellentscheidungen führen.
`two_packets` verbindet die Paketsumme mit der zuvor
geprüften Zwei-Impuls-Integration. Im Gegenbeispiel
`equal_charge_order_flip` enthalten beide Folgen
dieselben zwei nichtnulligen Impulse mit Beträgen
1/4 und 7/8. Beide möglichen ersten Impulse bleiben
unter der Schwelle 15/16. Bei verbleibender Hälfte des
ersten Pulses entstehen am zweiten Zeitpunkt die
Antriebe 1 und 11/16. Dort trifft zusätzlich dieselbe
Hemmung von 1/16 ein. Genau eine Reihenfolge reicht
für den Spike. In diesem Beispiel kommen in beiden
Fällen beide Pulse bis zur Deadline an. Ein Unterschied
in der Zahl der überhaupt rechtzeitig ankommenden
Pulse ist ein zusätzlicher möglicher Effekt in den
nativen Zeitarmen.
[Zwei-Impuls-Modell](LR-0090-F.md)

## Bezug zum gepaarten Motorversuch

Der [Vorabplan in NERVA_Modell](https://github.com/SirGator/NERVA_Modell/blob/main/research/baby1_native/afferent/PLAN.md)
prüft vier lernfreie Forks desselben Zustands vor dem
neuen Bild. Die Faktoren ändern nur erregende
Assoziationskontakte zur Motorik. Einer reduziert den
Paketbetrag auf ein Viertel. Der zweite verteilt
Laufzeiten von 80 bis 800 µs bei einem unveränderten
anatomischen Mittel von 440 µs je Ziel. Die über die
gesamte Probe beobachteten Paketanzahlen und Beträge
müssen bei der reinen Zeitintervention je Synapse
gleich bleiben. Diese Kontrolle erlaubt
unterschiedliche Ankunftsprofile vor q. Die negativ
wirksamen Assoziationseingänge und die Parameter des
motorischen Hemmpfads bleiben fest. Die ausgelösten
hemmenden Pakete können sich dennoch unterscheiden.

Die spätere Prüfserie enthielt 64 gepaarte Bildproben.
Bei reiner Laufzeitstreuung blieben Zahl und
Amplituden der 28.607 erregenden Projektionspakete
über die gesamte Probe erhalten. Der mediane Abstand
der beiden Quoren stieg auf den Proben mit zwei
Quoren von 20 auf 136 µs. Ohne zweites Quorum
innerhalb von 390 µs lagen 0/64 Proben im Referenzarm
und 10/64 bei reiner Streuung. Außerhalb der jeweils
aktuellen Refraktärzeit trafen 16.000 bzw. 21.365
Pakete ein. Ihre gesamte Ladung stieg dabei nur um
rund ein Prozent. Diese Messung erfasst neben
passiver Integration auch unterschiedliche
Refraktärverläufe. Bei einem Viertel der erregenden
Gewichte fehlte in 45/64 Proben jedes Quorum.
Bei gleichzeitiger Streuung waren es 58/64.
Die Kombination verfehlte die vorab festgelegte
Vorgabe zur zusätzlichen Auswahl bei wenig Warten.
[Messwerte](https://github.com/SirGator/NERVA_Modell/blob/main/research/baby1_native/afferent/results/holdout/groups.csv)

Ein Quorum verlangt zwei verschiedene Motorzellen.
Deshalb muss die Rechnung an beiden tatsächlich
quorumtragenden Zellen und deren jeweiligem ersten
Spike geprüft werden. Der Austausch einer dieser Zellen
kann ein unverändertes Quorum erklären. Beim nativen
Audit kann `potential_after` bereits den Reset nach
einem Spike enthalten. Für die Schwellreserve zählen
das zeitlich fortgeschriebene Potential vor der
Entscheidung, der Eingangsbatch und die wirksame
Schwelle. Aktivitätsabhängige Schwellen und erneute
Spikes des Hemmpfads bleiben messbare Eigenschaften
des fortgesetzten Zustands. Die Lean-Rechnung bestimmt
keine der im Gewebe erreichten Quorumquoten.

```bash
lake build Research.ActionChoice
lake env lean -DwarningAsError=true research/validation/CheckMotorInput.lean
```
