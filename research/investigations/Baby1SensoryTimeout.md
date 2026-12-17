# Baby-1 · Lokale Rückmeldefrist und verzögerte Bremse

Im bisherigen Debian-Versuch hat ein intrinsischer Motortreiber die
Erwerbshandlungen gewählt. Die Bildrückmeldung wirkte auf das getrennte
Lerngewebe. Das folgende Modell beschreibt eine zu prüfende lokale
Rückwirkung auf die Motorik. Es verwendet ausschließlich tatsächlich
zugestellte Signale in einem Kontaktpfad. Die Fristen sind Parameter
des untersuchten Mechanismus.
[Intrinsischer Erwerb](https://github.com/SirGator/NERVA_Modell/blob/af871f3ccff85dd91ac2b1541b86ff014b09ac96/research/action_effect/debian_goal_choice/intrinsic_live/README.md)

## Frist, Übernahme und Ausbreitung

Eine passende Kontextankunft muss der zugestellten Aktionskopie
vorausgehen. Bei Kopiezeit c und Kontextzeit k gilt im geprüften
Parametersatz `0 < c−k ≤ 70 ms`. Die Kontextspur und die Aktionskopie
müssen am selben lokalen Kanal zusammenkommen. Eine Kontextaktivierung
allein oder Warten ohne Kopie öffnet das Fenster nicht. Ein zugestellter
Rückmeldeimpuls im passenden Kanal qualifiziert genau in der offenen
Spanne `(c+2 ms, c+12 ms)`. Maßgeblich ist seine Ankunft am
Empfänger. Ein Ereignis genau an einem der beiden Ränder zählt nicht.

Die nächste passende Kontextankunft übernimmt die offene Änderung,
wenn sie frühestens bei `c+12 ms` eintrifft. Ohne passende Rückmeldung
wird eine Verstärkung des Bremskontakts übernommen, mit passender
Rückmeldung eine Abschwächung. Die Gewichtsgrenzen begrenzen den Betrag.
Eine vergangene Frist ohne diese nächste Ankunft erzeugt noch keine
Änderung. Das Ein-Kontakt-Modell beschreibt eine offene Frist und ihren
Folgekandidaten. Mehrere gleichzeitig offene Vorgänge und überschreibende
Kontextwechsel gehören zu einer weitergehenden Zustandsdynamik.
[Begrenzte Gewichtsänderungen](Baby1ArrivalLearning.md)

`Research.ActionChoice.SensoryTimeout.brake_at_iff` verbindet die
Übernahme mit dem Zeitpunkt eines tatsächlich beobachteten Spikes im
getrennten hemmenden Relais. Die daraus modellierte Bremse wird
frühestens bei der Übernahme ausgelöst und erreicht ihr Ziel nach der
eigenen Leitungszeit des Relais. Ein Relais-Spike ist eine Voraussetzung
des Satzes. Eine Erhöhung des Gewichts allein
liefert keinen Nachweis dafür, dass das Relais seine Schwelle erreicht.
`Research.ActionChoice.SensoryTimeout.qualifying_feedback_vetoes` zeigt,
dass eine passende rechtzeitige Rückmeldung die Verstärkung ausbleibender
Wirkung verhindert und stattdessen den Kontakt abschwächt. Die Aussage
betrifft diese neue Bremse. Für bereits aktive Hemmung gelten deren
eigene Dynamik und Leitungszeiten.

## Herkunft der Rückmeldung und Schutz anderer Kontexte

`Research.ActionChoice.SensoryTimeout.brake_excludes_other_channel`
beschränkt die Wirkung eines modellierten Bremspakets auf den Kanal,
in dem die Kopie ankam. Damit bleibt eine nützliche Wiederholung
derselben Handlung in einem anderen Kontext von diesem Paket frei,
wenn die lokale Verschaltung beide Kontexte tatsächlich trennt. Die
Annahme betrifft die realisierte Verschaltung. Die Formalisierung
leitet daraus keine selbstständig erworbene Kontexttrennung ab.

`Research.ActionChoice.SensoryTimeout.lost_effect_same_update` zeigt,
dass eine tatsächliche Umweltwirkung ohne zugestellte
Rückmeldung dieselbe lokale Änderung erzeugt wie eine ausbleibende
Wirkung. Das gilt bei gleichem lokalen Vorzustand für jede deterministische
Auswertung der zugestellten Eingänge. Umgekehrt kann ein unabhängiger
Umweltimpuls die Bremse verhindern, wenn er im selben Kanal und
Zeitfenster wie eine passende Handlungsfolge zugestellt wird. Der Satz
`Research.ActionChoice.SensoryTimeout.unrelated_pulse_same_update`
benötigt für dieses Gegenbeispiel keinen gemeinsamen Auslöser der beiden
physischen Ereignisse. Ihre gleiche zugestellte Darstellung genügt.
[Aktionskopie und kausale Beobachtung](LR-0090-H.md)

Die Modelltests setzen die Kopie bei 70.000 µs und die nächste berechtigte
Kontextankunft bei 96.000 µs an. Bei 81.999 µs unterbindet ein zugestellter
Impuls die neue Bremse. Ein zusätzlicher Mikrosekunden-Verzug im
Rückmeldepfad macht denselben Quellimpuls zu einem zu späten Empfängerereignis.
Wenn das hemmende Relais im Fall ohne Rückmeldung bei 96.500 µs feuert,
erreicht sein Paket bei 400 µs Laufzeit das Ziel bei 96.900 µs. Im
nativen Versuch sind Kontext und Kopie am Ziel, die tatsächlich
zugestellte Rückmeldung, die übernehmende Ankunft, die Gewichtsänderung
und die hemmende Ankunft getrennt messbar. Die physische Wirkung bleibt
eine weitere Beobachtung des Versuchs.
[Lean-Sätze](../lean/Research/ActionChoice/SensoryTimeout.lean) ·
[Fünf Modelltests](../validation/CheckSensoryTimeout.lean)

```bash
lake build Research.ActionChoice
lake env lean -DwarningAsError=true research/validation/CheckSensoryTimeout.lean
```
