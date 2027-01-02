# E-38 · Kann derselbe Kontext seinen Prüfrhythmus wechseln?

[E-37](E-37-probe-pauses.md) ·
[Rhythmus in Lean](../lean/Research/LocalDynamics/ProbeSwitch.lean) ·
[Evidenz in Lean](../lean/Research/LocalDynamics/ProbeBalance.lean) ·
[Versuch](../../../NERVA/examples/endogenous_probe/switching.rs) ·
[Wahrscheinlichkeitsrechnung](e38_balance.py)

## Hypothesen und Prüfplan vor den Netzläufen

Ein periodischer Fremdreiz konnte in E-37 einen der beiden Kontexte
täuschen. Hier soll jeder Kontext selbst auf die bisherige Rückmeldung
reagieren und seine Handlungsmuster vor der Festlegung variieren.
Wir trennen die Wirkung des Wechsels von der Wirkung eines längeren
Gedächtnisses.

### Entscheidung am Motor

Die zehn Zellen und die Kanten aus E-37 bleiben erhalten. Zusätzlich zu
den vier veränderlichen Prognosestärken sind jetzt zwei Laufzeiten
veränderlich. Jede Motorzelle erhält über H vier Mikrosekunden nach
einem eigenen Impuls die Information, ob mindestens ein Ziel geantwortet
hat. Bei zwei Antworten erregt auch F die Motorzelle. Wir vergleichen
drei Regeln bei acht Handlungen und acht Pausen je Kontext.

| Regel | Bedingung für den Wechsel nach vier Handlungen |
|---|---|
| Fest | Kein Wechsel |
| Eindeutig | Mindestens drei Antworten nur von X oder nur von Y, gezählt als H minus F |
| Beliebig | Mindestens dreimal mindestens eine Antwort, gezählt über H |

Am nächsten eigenen Motorimpuls kann der hemmende Eingang von der
Kopiezelle zwischen 127 und 63 µs wechseln. Das geschieht vor dem
zugehörigen Spike der Kopiezelle. Die Wirkung der vorangegangenen
vier Handlungen ist dann im selben Kontext bereits eingetroffen.
Ohne Handlungen gibt es keinen Wechsel. Die Verzögerungen und die
Schwelle von drei Antworten sind vorgegeben.

### Entscheidung am Prognosekontakt

Jeder Block umfasst acht Messungen mit vier eigenen Handlungen.
Für jedes Ziel gilt wie in E-37 der Wert S aus eindeutigen aktiven
Treffern abzüglich der Aktivierungen in den Pausen. Zwei Blöcke bilden
ein Paar. Wir bestätigen frühestens nach dem zweiten Block.

Die Handlungsfolgen 11001100 und 10101010 unterscheiden sich an vier
Stellen. Wechselt der Motor, muss ein wiederholtes Zielmuster über
beide Blöcke zusammen mindestens vier Abweichungen erzeugen. Daher ist
S₁ + S₂ höchstens 4. Ohne Wechsel nach der Regel Beliebig liegen im
ersten Block höchstens zwei Zieltreffer in Handlungen. Bei gleichem
Zielmuster und gleichem Rhythmus gilt dies auch im zweiten Block.
Somit ist **5 die kleinste ganzzahlige Schwelle**, die den wiederholten
Fremdreiz in beiden Fällen ausschließt. Ein exakt zum ersten Rhythmus
passender Fremdreiz erreicht 4. Für die Regel Eindeutig muss zusätzlich
der konkurrierende Sensorverlauf gleich bleiben.

Für den Langzeitvergleich erhält jeder offene Kontakt einen eigenen
Saldo Z mit Startwert 0. Nach einem vollständigen Paar gilt

    Z_neu = Z_alt + S₁ + S₂ − 4

Erst ein positiver Saldo hebt die Stärke von 0,25 auf 1,25.
Als Kontrolle verwerfen wir nach jedem erfolglosen Paar den Saldo.
Damit ist die Entscheidung im ersten Paar identisch. Wir prüfen auch,
wie lange ein echter Rücklauf nach einer Phase ohne Rückmeldung bis
zur Bestätigung braucht.

### Vorhersagen

1. Alle 16 direkten Zuordnungen sollen ab Besuch 17 genau die
   eindeutigen Ziele vorhersagen. Die beiden Startverzögerungen sind
   wie in E-37 auf A und B verteilt.
2. Wir wiederholen jede der 256 binären Folgen einmal, vorab festgelegt
   für beide Kontexte. Für jede Regel prüfen wir reinen Y-Hintergrund,
   direkten Y-Rücklauf mit Y-Hintergrund sowie direkten Y-Rücklauf
   mit konkurrierenden X-Signalen. Wir erwarten je Kontext bei reinem
   Hintergrund 9 Fehlbestätigungen mit festem und keine mit wechselndem
   Rhythmus. Bei echtem Rücklauf zählen wir die richtigen Bestätigungen.
3. Gegenproben betreffen zwei nur im ersten Block überlagerte Treffer,
   eine gezielt mitwechselnde Fremdfolge, einen indirekten Weg mit
   gleicher Laufzeit und eine durch passive Widersprüche erst später
   freigegebene Prüfung.
4. Über mehrere Paare vergleichen wir dieselben Reize mit und ohne
   Mitnahme des Saldos. Zusätzlich berechnen wir für unabhängige faire
   binäre Reize das Risiko einer ersten Bestätigung bis zu zehn Paaren.
   Die bedingte Rechnung und die gemessenen Ereignisfolgen werden
   getrennt ausgewiesen.

## Gemessene Ergebnisse im Ereigniskern

**Der Motor wechselt seinen Rhythmus abhängig von den eingetroffenen
Rückmeldungen.** Bei der Hauptregel Beliebig genügt dafür die lokale
Aktivität von H. Zur Bestätigung eines bestimmten Ziels zählen weiterhin
nur eindeutige Treffer und der Vergleich mit den Pausen.

### Wiederholung desselben Hintergrunds

Die Tabelle zeigt die Zahl der übernommenen Y-Prognosen je Kontext
unter 256 verschiedenen, im zweiten Block wiederholten Reizfolgen.
Jede der neun Kombinationen wurde als eigener Versuch mit beiden
Kontexten durchgeführt. Insgesamt waren es 2.304 Netzläufe.

| Reizbedingungen | Fest | Eindeutig | Beliebig | Bedeutung einer Übernahme |
|---|---:|---:|---:|---|
| Nur Y-Hintergrund | 9 | 0 | 0 | Fehlbestätigung |
| Direkter Y-Weg und Y-Hintergrund | 80 | 100 | 100 | richtige Bestätigung |
| Direkter Y-Weg und X-Hintergrund | 80 | 72 | 100 | richtige Bestätigung |

Ohne direkten Weg wechselte die Hauptregel in 80 von 256 Folgen den
Rhythmus, bei direktem Y-Weg in allen 256. Bei jeweils vier
Hintergrundsignalen pro Block fiel die Zahl der Fehlbestätigungen
von 1 auf 0 unter 70 Folgen. Die Zahl der richtigen Bestätigungen
stieg in beiden Mischversuchen von 17 auf 22 unter 70 Folgen.
Trotzdem blieben bei jeder Art von Hintergrund 156 von 256 echten
Zuordnungen mit der Hauptregel offen. Eine offene Prüfung löst weiter
Handlungen aus.

Die Gegenprobe mit wechselnder Konkurrenzaktivität erklärt den
Unterschied der beiden Auslöser. Y traf ohne direkten Weg exakt im
ersten Handlungsrhythmus ein und wiederholte sich im zweiten Block.
Bei den ersten beiden Treffern trat zusätzlich X auf. Die Regel
Eindeutig zählte zwei Antworten, behielt den Rhythmus und bestätigte
Y fälschlich mit 2 + 4 Punkten. Beliebig zählte vier Antworten,
wechselte und blieb mit 2 + 0 Punkten offen.

### Direkte Wege, verspäteter Start und Täuschung

Bei allen 16 direkten Zuordnungen stimmten die Prognosen ab Besuch 17
mit dem Prüfplan überein. Für A und B mit direktem Weg zu Y entstanden
die folgenden Handlungen. Die Wechsel erfolgten am fünften eigenen
Motorimpuls.

| Kontext | Erster Block | Zweiter Block | Änderung der Prognosestärke |
|---|---|---|---:|
| A | 11001100 | 10101010 | 1.036 µs |
| B | 10101010 | 11001100 | 1.068 µs |

In diesem Lauf gab das Netz 456 Spikes ab. Die Prüfung kontrollierte
außer den Handlungen auch die tatsächlichen Ankünfte der hemmenden
Kopien an beiden Motoren. Das schließt bereits unterwegs befindliche
Impulse des zeitversetzten anderen Kontexts ein. Die Verzögerung
änderte sich nur durch die lokale Regel am Motor. Die Umgebung und
alle eingespeisten Sensorreize wurden vor dem einzigen Aufruf von
`run_until` festgelegt.

Mit vorgegebener falscher Prognose X setzten zwei passive
Y-Widersprüche den Kontakt bei 214 µs aus. A prüfte ab Besuch 4,
bestätigte Y bei 1.228 µs und sagte es bei Besuch 20 voraus. B
blieb bei Y und gab keinen Motorimpuls ab. Ohne Plastizität blieben
die ursprünglichen Rhythmen erhalten und die Prognosen offen.

Ein ebenso schneller indirekter Weg über das erregende Relais und zwei
jeweils passend mitwechselnde vorab festgelegte Fremdfolgen lieferten
dieselben Prognosen, Handlungen, Antworten, Kontaktzustände,
Gewichtsänderungszeiten und Spikezahlen wie der direkte Weg.
Damit bleibt die Herkunft einer handlungsgebundenen Antwort offen.

### Zusatztest mit frei variierender zweiter Hälfte

Nach den periodischen Versuchen liefen alle 65.536 binären
Y-Hintergrundfolgen über 16 Besuche durch dasselbe Gewebe. A hatte
keinen direkten Weg, B einen direkten Y-Weg. Beide erhielten je
Besuchsnummer dasselbe Hintergrundsignal. Die Hauptregel bestätigte
Y für A in **697 Fällen** und für B in **23.808 Fällen**.
Alle Entscheidungen und Ankünfte der Kopien stimmten mit der
Auswertung nach dem Lauf überein.

Die Grenze von fünf Punkten erlaubt höchstens drei Abweichungen
in 16 Besuchen. Ohne echten Weg kann jede der 16 Stellen abweichen.
Bei echtem Weg unter reinem Y-Hintergrund können nur die acht
Pausen abweichen. Die übrigen acht Hintergrundbits sind frei.
Daraus folgen 1 + 16 + 120 + 560 = 697 und
256 · (1 + 8 + 28 + 56) = 23.808 Fälle. Die Zählung gilt auch
bei geändertem Rhythmus, weil die ersten acht Beobachtungen den
zweiten Rhythmus festlegen und jede Fortsetzung geprüft wird.

### Erholung nach ausbleibender Antwort

Der direkte Y-Weg blieb bestehen. Ein vorab festgelegter negativer
Sensorreiz unterdrückte die Antworten für A während der ersten
k Paare. Nach Ende der Störung war jede Antwort korrekt. Die
Tabelle nennt den ersten Besuch mit früher Y-Prognose für A.
B konnte in allen Läufen ab Besuch 17 korrekt vorhersagen.

| Stille Paare k | Saldo nach Misserfolg gelöscht | Saldo fortgeführt | Benötigte perfekte Paare mit Saldo |
|---:|---:|---:|---:|
| 0 | 17 | 17 | 1 |
| 1 | 33 | 49 | 2 |
| 2 | 49 | 81 | 3 |
| 4 | 81 | 145 | 5 |

Ein stilles Paar verringert Z um vier, ein perfektes erhöht Z um
vier. Nach k stillen Paaren sind mindestens k + 1 weitere Paare
nötig. Der Beweis in Lean gilt auch für beliebige spätere Antworten,
da kein Paar mehr als vier zum Saldo beitragen kann. Die
Erholungszeit ist somit im Modell über alle Vorgeschichten unbeschränkt.

## Bedingte Langzeitrechnung

Wir nehmen unabhängige Y-Hintergrundbits mit gleicher Wahrscheinlichkeit
für 0 und 1 je Besuch an. Es gibt keine passiven Widersprüche, keinen
zweiten aktiven Sensor und keine Ausfälle der Motorspur. Die folgende
Tabelle zeigt für **einen Kontext** die Wahrscheinlichkeit, bis zum
Ende von zehn Paaren mindestens einmal bestätigt zu haben. Das sind
160 mögliche Besuche je Kontext. Nach der ersten Bestätigung endet
die Prüfung. Diese Zahlen sind berechnet, die vollständige Aufzählung
im Netz erstreckt sich auf das erste Paar.

| Regel | Ohne direkten Weg, falsch | Mit direktem Y-Weg, richtig |
|---|---:|---:|
| E-37, einzelne Blöcke | 51,12 % | 99,94 % |
| E-38, Paare mit Rücksetzung | 10,14 % | 98,90 % |
| E-38, fortgeführter Saldo | 1,11 % | 75,09 % |

Der zufällige Hintergrund liefert bei beiden Rhythmen dieselbe
Fehlerverteilung. Der Unterschied in dieser Tabelle folgt aus
Blocklänge, Schwelle und Gedächtnis. Der eigenständige Nutzen des
Rhythmuswechsels wurde oben bei periodischen Reizen gemessen.

Die [exakte Rechnung](e38_balance.py) zählt nur Verläufe, die bisher
nie einen positiven Saldo erreicht haben. Bei b = 16 möglichen
Fehlerstellen ohne direkten Weg oder b = 8 mit direktem Weg
verteilen sich die Folgen eines Paars auf e Fehler mit dem
Binomialkoeffizienten C(b,e). Jeder überlebende Saldo z trägt zu
z + 4 − e bei, sofern dieser Wert höchstens null bleibt.

Für den unbegrenzten Zeithorizont ohne direkten Weg lässt sich
der ausgelassene Rest abschätzen. Für den ohne Stopp weitergerechneten
Saldo nach m Paaren ist der Erwartungswert von 3 hoch Z gleich
q hoch m mit q = 3⁴ · (2/3)¹⁶ = 65.536/531.441. Bei einer
Erstbestätigung ist 3 hoch Z mindestens drei. Die Summe der
Markow-Schranken ab Paar 11 ist daher höchstens
q¹¹ / (3 · (1 − q)), weniger als 3,82 · 10⁻¹¹.
Zusammen mit der exakten Zählung bis Paar 10 liegt die
Wahrscheinlichkeit einer jemaligen Fehlbestätigung im beschriebenen
Modell zwischen 1,1138863 % und 1,1138864 %. Die Rechnung setzt
unbegrenzt genaue Ganzzahlen voraus. Die Rust-Variante verwendet
einen auf Überlauf geprüften 64-Bit-Saldo.

## Einordnung

Lean beweist die Grenzen für wiederholte Muster, das Gegenbeispiel
für den ersten Auslöser, die minimale Schwelle, die Eindeutigkeit
der Bestätigung und die Erholungsgrenze. Die Wahrscheinlichkeiten
wurden separat mit ganzzahligen Häufigkeiten und rationaler
Arithmetik berechnet. Die Ereignissimulation prüft das zeitliche
Verhalten des konkreten Netzes.

**Nächste Frage.** Wie kann ein Kontakt zwischen fehlender
Gelegenheit zur Beobachtung und einer verlässlichen Gegenbeobachtung
unterscheiden? Ein unbegrenzt negativer Saldo schützt vor Zufallstreffern
und kann spätere echte Zusammenhänge lange verdecken. Eine Untergrenze
für den Saldo würde die Erholung beschleunigen, könnte aber das
langfristige Fehlerrisiko wieder erhöhen. Beide Folgen müssen gemeinsam
geprüft werden.

## Reproduktion

```bash
cargo test --manifest-path NERVA/Cargo.toml --release --example endogenous_probe --locked --offline
cargo run --manifest-path NERVA/Cargo.toml --release --example endogenous_probe --locked --offline -- --switch
python3 NERVA_Math/research/experiments/e38_balance.py
(cd NERVA_Math && lake build +Research.LocalDynamics)
```

Der vollständige Lauf mit `--switch` enthält zusätzlich zu den
Regressionstests die Aufzählung aller 65.536 Folgen in `all_pairs`.
Die übrigen Felder heißen `direct_worlds`, `periodic`, `controls`
und `recovery`. Die 19 Rust-Tests des Beispiels bestanden lokal und
auf einer separaten Kopie des NERVA-Stands `8b50933` mit denselben
vier Beispieldateien. Beide vollständigen Läufe lieferten bytegleiches
JSON. Die Ausgaben von E-35 bis E-37 blieben unverändert.
