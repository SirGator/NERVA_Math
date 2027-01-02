# E-40 · Ein Netz lernt weiter

[Netz](../../../NERVA/examples/continual/graph.rs) ·
[Plastizität](../../../NERVA/examples/continual/plasticity.rs) ·
[Prozess und Zustände](../../../NERVA/examples/continual/main.rs) ·
[Lean](../lean/Research/LocalDynamics/Continual.lean) ·
[Versuchsplan und Auswertung](program/continual.py) ·
[Rundgang](program/World.md) · [Start und Fortsetzung](program/Continual.md)

**Ein gespeichertes Netz aus dem Zeichenversuch steuerte anschließend
einen Rundgang und lernte veränderte Ausgänge aus den Folgen seiner
eigenen Handlungen.** Die Raumkennzeichen hatten dieselbe Bedeutung wie
die Zeichenpaare. Eine zusätzliche Probe mit einer anderen Bedeutung
des dritten Zeichens von hinten ergab 48 von 96 Treffern.

## Was gemeinsam lernt

[E-39](E-39-parallel-program.md) prüfte die Teilaufgaben in getrennten
Modellen. Hier arbeitet pro Lauf eine einzige native NERVA-Simulation
mit 107 Neuronen und 514 Synapsen im vollständigen Modell. Sie erhält
weder eine Phasenkennung noch einen Reset bei Aufgabenwechsel. Zwei
bis zwölf Zeichen gehen nacheinander über vier Rezeptoren ein. Die
Umgebung markiert das Ende. Das Netz gibt vor jeder Rückmeldung die
frühe Klassenvorhersage, die Motorentscheidung, eine mögliche
Probehandlung und eine Anfrage aus.

1. **Kontextbildung.** Zwei zeitversetzte Gruppen von Eingängen
   erfassen die beiden letzten Zeichen im Abstand von 8 µs. Bei
   unbekannter Kombination läuft eine Erregung durch einen Vorrat von
   16 freien Zellen. Die erste verfügbare Zelle übernimmt die zwei
   aktiven Eingänge, deaktiviert ihren Rekrutierungskontakt und
   unterbricht die Suche durch Hemmung. Eine bekannte Kombination
   stoppt die Suche vor dem ersten Schritt. Die Reihenfolge der
   Begegnungen bestimmt die Belegung. Beim allerersten Auftreten ist
   die Zelle noch nicht rechtzeitig für die Vorhersage gebunden.
2. **Geteilte Zuordnungen.** 64 plastische Kontakte ordnen den
   Kontexten vier mögliche Sensorfarben zu. Acht weitere Kontakte
   verbinden diese Farben mit zwei Ausgängen. Verschiedene Kontexte
   derselben Farbe teilen sich die erlernte Bewegung. Gegenseitige
   Hemmung verhindert eine eindeutige Ausgabe bei konkurrierenden
   Vorhersagen. Die Vorhersagen erreichen die Ausgänge nach 7 und
   11 µs, die Anfrage folgt nach 13 µs. Externe Rückmeldung ist
   frühestens nach 16 µs möglich.
3. **Lokales Lernen.** Jede gerichtete Bestätigung oder Widerlegung
   setzt eine Folge fort oder beginnt eine Gegenfolge. Ab dem zweiten
   gleichen Vorzeichen ändert sich der Evidenzwert um eins in
   [−4, 4]. Die Stärke beträgt `(3 + clamp(z, −2, 2)) / 4`. Innere
   Evidenz kann weiter wachsen, während die Stärke bereits gesättigt
   ist. Bestätigte Gegenevidenz bei z ≤ 0 schaltet den Kontakt ab.
   Eine schwache Spur ermöglicht ab z ≥ 1 seine Rückkehr.
   Fehlende oder mehrdeutige Beobachtungen lassen die betreffende
   Zuordnung unverändert. Die Motorschicht lernt bei eindeutiger
   Übereinstimmung der frühen und der späten Farbe. Damit bleiben
   irreführende Zwischenmeldungen vom Motorlernen getrennt.
4. **Antrieb und Handlung.** Bei ausbleibender eindeutiger
   Motorantwort feuert die Anfragezelle. Bei einer festen Zuordnung
   hemmt die Motorantwort die Anfrage. Eine langsam integrierende
   Zelle je Kontext und ein sich bei Inaktivität erholender Kontakt
   ermöglichen erneute Prüfungen. Die Umwelt darf schweigen. Im
   Bewegungsversuch führt das Netz bei fehlender eindeutiger Wahl
   einen Probeimpuls am ersten Ausgang aus. Eine lokale Kopie der
   Handlung und die spätere Bewegungsrichtung liefern Evidenz.

Die Rollen der Eingänge, zwei zeitliche Positionen, Zeitfenster,
Hemmung, Zahl der Klassen und der endliche Zellvorrat sind vorgegeben.
Die 16 Belegungen und beide Zuordnungsstufen entstehen während des
Laufs. Abschalten und Reaktivieren nutzen vorhandene Verbindungen.
Es gibt noch kein freies Wachstum über den Vorrat hinaus.

## Der kontinuierliche Zeichenstrom

Die Seeds 401, 409 und 419 bestimmen die Kartenzuordnung, die
Startgewichte, die Reihenfolge und die wechselnden vorangestellten
Zeichen. Der erste Abschnitt zeigt acht Räume, zwei je Farbe. Danach
treten alle 16 geordneten Paare auf. Ein Block enthält jeden aktuell
verfügbaren Raum genau einmal. Alle Entscheidungen werden vor dem
zugehörigen Update gewertet. Eine ausbleibende Bewegung zählt als Fehler.

| Phase | Blöcke | Aufgabe | Richtige Entscheidungen | Davon Treffer in den letzten acht Blöcken |
|---|---:|---|---:|---:|
| Erwerb | 32 | Acht Paare mit Farbe und Ausgang | 655/768 | 192/192 |
| Erweiterung | 16 | Acht zusätzliche Paare, nur Farbrückmeldung für alle | 686/768 | 384/384 |
| Sensorausfall | 16 | Alle Antworten fehlen | 768/768 | 384/384 |
| Mehrdeutigkeit | 8 | Auf Anfragen feuern alle Antwortkanäle | 384/384 | 384/384 |
| Einzelfehler | 14 | Erste erfragte Farbe je Raum falsch | 672/672 | 384/384 |
| Senderwechsel | 48 | 12 von 16 Farben wechseln, Motorregel bleibt | 1.155/2.304 | 384/384 |
| Motorwechsel | 48 | Andere Ausgänge für Farben 1 und 3 | 2.051/2.304 | 384/384 |
| Rückkehr | 64 | Ursprüngliche Farben und Ausgänge | 2.255/3.072 | 384/384 |

Von den 384 Entscheidungen zu neu eingeführten Paaren waren 302
richtig, in den letzten acht Blöcken 192 von 192. Das Netz konnte
die bekannte Farb-Motor-Zuordnung beim Lernen neuer Paare verwenden,
obwohl in der gesamten Erweiterungsphase die Motorreferenz fehlte.

### Vergleich bei denselben Eingaben

| Variante | Treffer von 11.040 | Keine eindeutige Motorwahl | Anfragen | Rückmeldungen | Unveränderte Räume beim Senderwechsel |
|---|---:|---:|---:|---:|---:|
| Integriert | 8.626 | 289 | 1.844 | 1.724 | 576/576 |
| Nur bei Unsicherheit | 7.965 | 195 | 195 | 195 | 576/576 |
| Ohne Lernfreigabe | 7.939 | 681 | 2.176 | 1.724 | 208/576 |
| Ohne Konsolidierung | 8.682 | 682 | 2.171 | 1.724 | 576/576 |
| Rückmeldungen zufällig verteilt | 8.077 | 1.100 | 2.537 | 1.724 | 560/576 |

Die beiden ersten Varianten bekommen Rückmeldung auf eigene Anfrage,
soweit verfügbar. Die beiden nächsten erhalten alle Beobachtungen
an denselben Stellen wie das integrierte Netz, unabhängig von ihren
eigenen Anfragen. Die Zufallskontrolle verteilt die gleiche Zahl an
Rückmeldungen innerhalb eines Blocks neu. Ihre jeweilige Antwort
entspricht dem dann aktiven Reiz und der Störungsregel der Phase.
Die Rückmeldungszahlen zählen auch mehrdeutige Meldungen.

Die Freigabe schützt bei einem Wechsel der vorgelagerten Zuordnung.
Für die Konsolidierung ergibt sich ein gemischtes Bild. Ohne sie gab
es 56 Treffer mehr und 393 zusätzliche Enthaltungen. Eine generelle
Überlegenheit der Kombination ist damit offen.

### Acht weitere Zyklen im selben Netz

Unmittelbar anschließend folgen acht Zyklen mit je 64 Blöcken
Senderwechsel, Motorwechsel, Rückkehr und Ausfall. Nur das integrierte
Netz durchläuft diesen Abschnitt. Pro Seed umfasst der Hauptlauf
36.448 Entscheidungen und damit 9,33 Sekunden simulierte Zeit bei
256 µs pro Schritt. Über die drei Läufe waren einschließlich aller
Übergänge **88.941 von 109.344 Entscheidungen richtig (81,34 %)**.
Es gab 16.574 Anfragen. Am Ende jeder der 32 zusätzlichen Phasen
stimmten alle Entscheidungen der letzten acht Blöcke. Der Verlust
während des Umlernens bleibt in der Gesamtquote enthalten.

Jedes Netz belegte alle 16 Kontextzellen, deaktivierte über die Zeit
304 Übertragungskontakte und reaktivierte 252. Die Zählung umfasst
wiederholte Änderungen derselben Kontakte. In einem Schritt gab es
höchstens 45 Spikes, im geprüften Ruhefenster keine. Die Warteschlange
war nach jedem Schritt leer. Bei einer Unterbrechung nach Schritt 113
und erneut nach 1.419 wurden Eingaben, Entscheidungen, Anfragen und
Quittungen mit einem durchgängigen Prozess verglichen. Alle drei
abschließenden Zustandsdateien waren bytegleich zu ihren Referenzen.
Wiederholungen werden nicht als zusätzliche Stichproben gezählt.

## Wenn lange Abwesenheit eine Nachprüfung verhindert

In einer nachträglichen Kontrolle änderte sich der Ausgang eines
bereits bekannten Kontexts. Dazwischen erschien immer wieder ein
zweiter Kontext mit anderer Farbe und unverändertem Ausgang. Die
erste Fassung der Prüfzelle konnte bei großen Abständen dauerhaft
unter ihrer Schwelle bleiben. Die ergänzte Verbindung verwendet
NERVAs Kurzzeitplastizität mit vollständigem Verbrauch pro Impuls.

| Abstand in Schritten | Antrieb | Anfragen bei 144 Besuchen | Treffer | Letzte acht Besuche je Seed |
|---:|---|---:|---:|---:|
| 16 | Prüfzelle allein | 21 | 36/144 | 24/24 |
| 16 | Mit erholendem Kontakt | 21 | 36/144 | 24/24 |
| 1.024 | Prüfzelle allein | 0 | 0/144 | 0/24 |
| 1.024 | Mit erholendem Kontakt | 144 | 126/144 | 24/24 |

Die Korrektur kostet beim zweiten Abstand eine Anfrage pro Besuch.
Bei Abstand 16 bleibt die Anpassung langsam. Eine seltenere Anfrage
senkt den Aufwand und verlängert die Zeit bis zur Korrektur.

Für den Zeitabstand Δ und τ = 1.000.000 µs sei r = exp(−Δ/τ).
Die Prüfzelle integriert x′ = r x + 5/32 und setzt sich ab 1 zurück.
Bei eindeutiger Motorentscheidung verbleibt 1/2 Antrieb der
Anfragezelle. Der zusätzliche Kontakt erholt sich mit τ/4 und
liefert 5/4 · (1 − r⁴). Unterbleibt die Anfrage, gilt r > 7/8.
Damit liegt die Ladung nach n solchen Besuchen mindestens bei
5/4 · (1 − (7/8)ⁿ). Bei n = 13 überschreitet diese Untergrenze die
Schwelle. In [Lean](../lean/Research/LocalDynamics/Continual.lean)
beweist `Audit.query_by_thirteen` mindestens eine Anfrage innerhalb
von 13 erkannten Besuchen für beliebige Abstände im reellen Modell.
Die Garantie betrifft die Anfrage. Über tatsächliche Rückmeldungen,
deren Zuverlässigkeit und die Gleitkommaimplementierung entscheidet
sie nicht.

## Folgen der eigenen Handlung

Vom Endzustand des Zeichenstroms gehen zwei getrennte Fortsetzungen
aus. In der ersten führten alle 1.152 Schritte ohne weitere
Rückmeldung vorwärts, alle 48 Rundgänge gelangen. Im anschließenden
Gegentest kehrte ein vorangestelltes Zeichen bei gleichem Endpaar die
richtige Bewegung um. Diese Information ist außerhalb des erfassten
Fensters. Es gelangen nur 48 von 96 Entscheidungen.

In der zweiten Fortsetzung öffneten sich bereits veränderte Ausgänge.
Im [Bewegungsversuch](program/effects.py) bestimmt die tatsächlich
ausgeführte Handlung den nächsten Raum. Bei Nachfrage erhält das Netz
die Farbe des verlassenen Raums und seine Bewegungsrichtung. Die
Umgebung übermittelt keinen gewünschten Ausgang. Eine Runde erfordert
16 Räume Nettovorsprung in 24 Entscheidungen.

| Versuch | Erwerb | Nach Wechsel | Letzte 16 Episoden je Seed nach Wechsel |
|---|---:|---:|---:|
| Neues Netz, Farbe und Richtung | 134/144 | 174/192 | 48/48 |
| Neues Netz, nur Farbe | 0/144 | 0/192 | 0/48 |
| Aus dem Zeichenstrom fortgesetzt, Farbe und Richtung | bereits trainiert | 174/192 | 48/48 |

Bei zwei komplementären Ausgängen bestimmen die Kopie der Handlung
und das Vorzeichen der Bewegung den richtigen Ausgang vollständig.
`progress_history` beweist die Gleichheit der lokalen Lernverläufe
bei identischen akzeptierten Beobachtungen. `progress_flip` zeigt
die Umkehr der Evidenz, wenn eines der beiden Bits falsch ist. Das
Verfahren setzt auch die späte Farbe als Sensorinformation voraus.
Der [separate Rundgang mit Ausgangsreferenz](program/World.md)
untersucht die Wirkung der Nachprüfung bei Stillstand im Zweifelsfall.

## Reichweite

Der Versuch zeigt fortgesetztes Lernen in einer kleinen kontrollierten
Umgebung und reproduzierbare Zustandsübergabe. Die drei Seeds und
voneinander abhängigen Schritte tragen keine Aussage über beliebige
Umwelten oder monatelange Stabilität. Das bestehende Token-Modell
und die laufende Debian-Entwicklung blieben unverändert. Der nächste
Test sollte zeitliche Kontexte variabler Länge und unzuverlässige
Sinnesrückmeldungen im selben Prozess prüfen. Besonders aufschlussreich
wäre ein Vergleich bei gleicher Zahl von Anfragen mit nur teilweise
beobachtbaren Handlungsfolgen.
