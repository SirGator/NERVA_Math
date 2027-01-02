# E-36 · Wann öffnet ein Widerspruch die eigene Prüfung wieder?

[E-35](E-35-endogenous-probe.md) ·
[Lean](../lean/Research/LocalDynamics/ProbeRevision.lean) ·
[Versuch](../../../NERVA/examples/endogenous_probe/revision.rs)

## Fragestellung

Eine falsche Einzelprognose blockierte in E-35 genau die Prüfung,
die sie widerlegen könnte. Kann eine unabhängige Beobachtung den Motor
für den betroffenen Kontext wieder freigeben, ohne ihm eine Handlung
vorzuschreiben? Kann eine nachfolgende eigene Prüfung auch einen
irreführenden äußeren Hinweis korrigieren?

## Lokale Regel vor der Messung

Jeder der vier plastischen Kontakte hat einen von fünf Zuständen.
Die effektive Stärke bleibt auf die drei Werte aus E-35 beschränkt.

| Zustand | Stärke | Bedeutung |
|---|---:|---|
| Leer | 0,25 | keine bestätigte Zuordnung |
| Vorläufig | 0,75 | eine passende aktive Antwort |
| Bestätigt | 1,25 | frühe Vorhersage |
| Zweifel | 1,25 | eine widersprechende passive Beobachtung |
| Ausgesetzt | 0,25 | zweite widersprechende passive Beobachtung |

**Passive Beobachtung.** Ein einzelner Spike der Gegenzelle anstelle
der eigenen Zelle führt von Bestätigt zu Zweifel. Nur eine unmittelbar
folgende zweite solche Beobachtung führt zu Ausgesetzt. Eine passende,
fehlende oder doppelte Beobachtung hebt einen einzelnen Zweifel auf.
Diese Regel folgt dem Prinzip aufeinanderfolgender Evidenz aus E-19.
Zwei ist die kleinste Zahl, die einen einzelnen Ausreißer übersteht.
Passive Beobachtungen stärken keinen Kontakt.

**Aktive Antwort.** Nur ein eindeutiger Rücklauf auf eine eigene
Prüfung kann eine Zuordnung aufbauen. Zwei aufeinanderfolgende
passende Antworten führen über Vorläufig zu Bestätigt. Eine Antwort
nur der Gegenzelle setzt einen offenen Kontakt auf Leer. Bei fehlender
oder doppelter Antwort verfällt ein vorläufiger Treffer. Ein ausgesetzter
Kontakt bleibt dann ausgesetzt. Bestätigt und Zweifel ignorieren diese
Phase. Damit gilt die Regel für den Fall höchstens einer bereits
bestätigten Vorhersage je Kontext. Zwei gleichzeitig bestätigte
Vorhersagen sind eine eigene Grenze.

## Versuchsaufbau

Wir behalten die zehn Zellen, vier plastischen Kontakte und
Motorverschaltung von E-35. Die direkte Zuordnung der Motoren und
die zeitgleiche Echokorrektur bleiben während eines Laufs fest.
Der Versuch benutzt einen einzigen Lauf des Ereigniskerns. Vor dem
Start werden ausschließlich die passiven Reize an X und Y festgelegt,
unabhängig von den späteren Motorimpulsen. Keine Zelle erhält eine
Markierung, ob ein Reiz wahr oder falsch ist.

| Zeit ab Kontext in µs | Vorgang |
|---:|---|
| 1 | Frühprognose aus den Kontaktstärken |
| 3 | Motorentscheidung des Gewebes |
| 5 | sensorische Antwort bei einer Prüfung |
| 12 | lokale Auswertung der Antwort |
| 15 | vorab festgelegter unabhängiger Reiz |
| 22 | lokale Auswertung des Reizes |

Zur lokalen Auswertung gibt es zwölf zusätzliche feste Verbindungen.
X und Y senden je eine schwache Spur an sich selbst und an die jeweils
andere Zelle. Laufzeit 6 µs und Stärke 1/8 sorgen dafür, dass beide
Spuren zusammen unter der Schwelle bleiben. Beide Kontextzellen
lösen an beiden Zielzellen nach 12 und 22 µs je einen Auslesespike
aus. Die Lernregel am Kontakt liest nur die unmittelbar zuvor
eingetroffenen Spuren der eigenen Zielzelle und ihrer Eingänge.
Die beiden gleichzeitigen Auslesespikes erregen H und F gleichartig.
Deren Wirkungen auf die Motoren heben sich auf. Die Auslesespikes
sind kein Teil der beiden Messfenster. Der zusätzliche Aufwand
dieser vorgegebenen Zeitstruktur wird mitgezählt.

## Entscheidungskriterien

1. **Schutz.** Ausgehend von genau einer bestätigten Vorhersage darf
   ein einzelner Gegenreiz keine Stärke und keinen Motor verändern.
   Auch bei isolierten Gegenreizen mit einer Lücke, einer passenden
   oder doppelten Beobachtung dazwischen darf die Prüfung nicht starten.
2. **Selektivität.** Zwei aufeinanderfolgende Widersprüche sollen beim
   nächsten Kontextbesuch genau den betroffenen Motor aktivieren.
   Bei eindeutiger Antwort erwarten wir zwei Prüfungen und anschließend
   die richtige Prognose. Der zweite Kontext bleibt unverändert.
3. **Prüfung vor Übernahme.** Derselbe passive Reizverlauf bei zwei
   entgegengesetzten direkten Zuordnungen soll zu verschiedenen
   Endprognosen führen. Bei fehlendem oder doppeltem Rücklauf muss
   die Prüfung offen bleiben. Ohne Widerspruch soll die falsche
   Gewissheit aus E-35 bestehen bleiben.
4. **Systematische Prüfung.** Für beide Kontexte, beide anfänglichen
   Prognosen des betroffenen und des unbetroffenen Kontexts sowie
   alle vier direkten Rückläufe prüfen wir alle 256 Folgen von vier
   passiven Beobachtungen auf den Besuchen 2 bis 5. Wir vergleichen
   Frühprognose, Motor, Antwort und Endzustand mit der diskreten
   Regel. Zwölf Besuche je Kontext lassen Zeit zur erneuten Prüfung.
5. **Gegenproben.** Bei eingefrorenem Lernen soll der Hinweis keine
   Prüfung auslösen. Ohne direkten Weg und ohne Echokorrektur kann
   das eigene Echo weiterhin eine falsche Antwort vortäuschen.

### Zusatzkontrolle vor der ersten Messung

Ein Zeitfenster allein weist keinen Motorimpuls nach. Daher ergänzen
wir zwei weitere feste Leitungen von der hemmenden Kopiezelle zu X
und Y. Bei einem Motorimpuls nach 3 µs feuert die Kopiezelle nach 4 µs.
Ihre schwache Spur erreicht die Zielzellen nach weiteren 7 µs.
Die Auswertung bei 12 µs akzeptiert eine aktive Antwort nur mit dieser
zeitgleichen Motorspur. Somit sind es insgesamt 14 zusätzliche feste
Kanten bei unverändert zehn Zellen. Die Stärke 1/8 lässt den
Auslesespike bei Schwelle 1 und Eingang 1,25 weiterhin zu.

Wir legen zwei fremde Reize in die aktive Phase, zunächst ohne
Motorimpuls, dann bei tatsächlich aktiver Prüfung ohne direkten Weg.
Die erste Täuschung soll die Motorspur verhindern. Die zweite kann
das lokale Verfahren nicht aus der Zeitlage allein erkennen. Als
Gegenprobe überbrücken wir die Prüfung der Motorspur oder trennen
die Spurleitungen ab.

## Ergebnisse

**Ein Widerspruch änderte den internen Zustand bei unveränderter
Übertragungsstärke.** Erst der zweite unmittelbar folgende Widerspruch
setzte die Vorhersage aus. Welches Ziel das Gewebe danach vorhersagte,
hing von den Antworten auf seine eigenen Prüfimpulse ab.

Für jede Kombination der Ausgangsbedingungen enthielten 40 der 256
Reizfolgen mindestens ein Paar aufeinanderfolgender Widersprüche.
In 16 Folgen endete das erste Paar bei Besuch 3, in je 12 bei Besuch
4 oder 5. Der erste Motorimpuls war also bei Besuch 4, 5 oder 6 zu
erwarten. Die Auswertung nach dem Lauf stimmte in allen 8.192 Fällen
bei Prognosen, Motorimpulsen, Antworten und Endzuständen mit der
Vorhersage überein. Der unbeteiligte Kontext gab keinen Motorimpuls ab.

| Verlauf im betroffenen Kontext | Fälle | Prüfimpulse pro Fall |
|---|---:|---:|
| Kein Paar von Widersprüchen, Prognose bleibt erhalten | 6.912 | 0 |
| Falsche Prognose korrigiert | 320 | 2 |
| Richtige Prognose nach irreführenden Hinweisen wiederhergestellt | 320 | 2 |
| Kein oder doppelter Rücklauf, Prüfung bis zum Ende offen | 640 | 7 bis 9 |

Insgesamt begannen 1.280 erneute Prüfungen mit zusammen 6.464
Motorimpulsen. Von 2.048 Fällen mit eindeutig falscher Ausgangsprognose
blieben 1.728 falsch, weil der auslösende Doppelwiderspruch fehlte.
Die Fallzahlen ergeben sich aus der vollständigen Aufzählung der
gewählten Reizfolgen. Sie schätzen keine Häufigkeiten in einer offenen
Umwelt.

### Gleiche Hinweise, verschiedene Antworten

In beiden Läufen sagte A zunächst X voraus. Zwei passive Y-Signale
bei Besuch 2 und 3 setzten den Kontakt zu X bei 214 µs aus. Der Motor
für A feuerte bei Besuch 4 und 5. Die beiden aktiven Antworten änderten
die Stärke bei 268 und 332 µs. Bei direktem Rücklauf Y sagte A ab
Besuch 6 Y voraus, bei Rücklauf X wieder X. B blieb auf Y festgelegt.
Mit eingefrorenem Lernen gab es trotz beider Hinweise keine Prüfung.
In einem weiteren Test konnten auch beide Kontexte zeitversetzt ihre
Prognosen wechseln.

### Nachträgliche Kontrolle mit selbst gelerntem Fehler

Hier starteten alle vier Kontakte leer. Die festen direkten Wege
führten von A zu Y und von B zu X. Bei den ersten beiden Besuchen
von A unterdrückte ein vorab festgelegter Störreiz die Antwort Y
und löste X aus. Die Störung endete vor dem ersten passiven Hinweis.
Lernen, Störung und Korrektur liefen ohne Neustart ab.

| Passive Hinweise für A | Frühe Prognose für A ab Besuch 3 | Motorbesuche A | Motorbesuche B |
|---|---|---|---|
| Keine | durchgehend X | 1, 2 | 1, 2 |
| Y bei Besuch 4 | durchgehend X | 1, 2 | 1, 2 |
| Y bei Besuch 4 und 5 | X bis 5, offen bei 6 und 7, Y ab 8 | 1, 2, 6, 7 | 1, 2 |

Die Sensorstörung allein zu beenden genügte nicht. Erst nach den
beiden Hinweisen konnte das Netz die jetzt wieder zuverlässige
Rückmeldung durch eine eigene Handlung erreichen. In Lean zeigt
`corrected_from_empty` diesen Verlauf für beide Richtungen. Der Satz
`settled_without_hints` gilt für beliebig viele Besuche ohne passive
Hinweise. Auch eine falsche bestätigte Einzelprognose bleibt dann
erhalten, unabhängig davon, welche Antwort eine Prüfung liefern würde.

### Was die Motorspur belegt

Zwei fremde Y-Signale im Antwortfenster ohne Motorimpuls blieben
wirkungslos. Bei überbrückter Prüfung der Motorspur entstand dagegen
eine zweite bestätigte Zuordnung neben X. Bei abgetrennter Motorspur
konnte das Netz selbst einen echten eindeutigen Rücklauf nach der
Aussetzung nicht übernehmen. Es prüfte neunmal bis zum Ende.

**Gegenbeispiel zur kausalen Deutung.** Ohne direkten Weg trafen zwei
fremde Y-Signale genau während zweier echter Prüfungen ein. Die
aufgezeichneten Antworten und Endzustände waren identisch zum Lauf
mit direktem Weg zu Y. Auch ein unkompensiertes eigenes Echo konnte
ohne direkten Weg X bestätigen. Die Motorspur belegt die eigene
Aktivität. Die Herkunft der zeitgleichen Antwort bleibt offen.

## Formale Reichweite und Aufwand

Lean beweist für das diskrete Modell unter anderem den Schutz der
Stärken beim ersten Widerspruch, die Aussetzung beim zweiten, die
Festlegung in beide Richtungen nach zwei passenden Prüfantworten und
das Ausbleiben einer Verstärkung für beliebig lange rein passive
Folgen. Das Modell erfasst auch die fehlende Motorspur und das
Gegenbeispiel mit zwei zeitgleichen Fremdsignalen. Die Beweise setzen
getrennte Zeitfenster voraus. Die Umsetzung in der Ereignissimulation
wurde für die angegebenen Fälle experimentell geprüft.

Auch ohne Motorimpulse kosten die beiden Auslesezeitpunkte je Besuch
vier zusätzliche Spikes an X und Y, insgesamt 96 bei 24 Besuchen.
Einschließlich der nachgeschalteten Aktivität zählte der Lauf ohne
Hinweise 264 Spikes gegenüber 72 bei zwei festgelegten Prognosen in
E-35. Der Lauf mit Korrektur der vorgegebenen Fehlprognose kam auf
274 Spikes. Zeitfenster, Spurleitungen und Echokorrektur sind
vorgegeben. Die Schwelle von zwei Widersprüchen ist eine
Modellentscheidung. Für dauerhaft mehrdeutige Antworten gibt es
bisher keine Begrenzung der Zahl der Prüfungen über die Laufzeit.

**Nächster kleiner Test.** Kann das Gewebe selbst den Zeitpunkt seiner
Prüfimpulse variieren und dieselbe sensorische Aktivität auch in
Pausen auswerten? Bei gleicher Zahl von Y-Signalen soll ein an die
Handlung gebundener Rücklauf häufiger zur Bestätigung führen als
ein unabhängig laufender Reiz. Ein zeitgleich mit jeder Handlung
ausgelöster indirekter Weg bleibt eine gesonderte Gegenprobe.

## Reproduktion

```bash
cargo test --manifest-path NERVA/Cargo.toml --release --example endogenous_probe --locked --offline
cargo run --manifest-path NERVA/Cargo.toml --release --example endogenous_probe --locked --offline -- --revision
(cd NERVA_Math && lake build +Research.LocalDynamics)
```

Das JSON enthält die Aufzählung unter `sweep`, die Einzelkontrollen
unter `scenarios` und die nachträgliche Kontrolle unter `learned_error`.
Die Masken 0, 1, 2 und 3 stehen für keine Antwort, X, Y und beide.
Alle zehn Tests des Beispiels bestanden sowohl lokal als auch auf
einer separaten Kopie des veröffentlichten NERVA-Stands `8b50933` mit
den beiden Beispieldateien. Beide Läufe lieferten bytegleiches JSON.
Ohne `--revision` blieb die Ausgabe von E-35 unverändert.
