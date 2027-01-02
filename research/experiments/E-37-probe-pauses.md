# E-37 · Was verrät die Pause zwischen zwei Handlungen?

[E-36](E-36-probe-revision.md) ·
[Lean](../lean/Research/LocalDynamics/ProbePauses.lean) ·
[Versuch](../../../NERVA/examples/endogenous_probe/pauses.rs)

## Fragestellung

In E-36 konnten zwei fremde Sensorsignale während eigener Handlungen
eine falsche Prognose herstellen. Kann das Gewebe die Aktivität
derselben Sensoren in selbst erzeugten Handlungspausen nutzen, um
solche Zufallstreffer seltener zu bestätigen? Was kann es so über
den Rückweg feststellen?

## Herleitung vor der Messung

Wir behalten die zehn Zellen, vier plastischen Kontakte, die Motorspur
und die passiven Widersprüche aus E-36. Zwei neue feste Kanten führen
von der hemmenden Kopiezelle zu den Motoren. Nach einem Motorimpuls bei
3 µs feuert die Kopiezelle bei 4 µs. Bei einer Kantenlaufzeit von
\(64k-1\) µs erreicht ihre Hemmung genau die Motorentscheidung desselben
Kontexts \(k\) Besuche später. Sie senkt den offenen Antrieb von 1,25
auf 0,50 bei Schwelle 1. Die beiden Kontexte liegen 32 µs auseinander.

Für einen offenen Kontext ohne frühere Impulse gilt in der diskreten
Betrachtung \(m_t=1-m_{t-k}\), mit \(m_t=0\) vor dem ersten Besuch.
Bei \(k=2\) erwarten wir die Folge `11001100` und damit abwechselnd
Abstände von einem und drei Besuchen. Bei \(k=1\) erwarten wir
`10101010`. Eine 1 bezeichnet eine Handlung. Im Hauptversuch erhalten
A und B verschiedene Verzögerungen. Die Verzögerungen bleiben fest.
Das Netz erzeugt die Pausen durch die Rückwirkung seiner eigenen
Impulse. Ein zufälliger oder gelernter Zeitplan ist damit nicht belegt.

Jeder offene Kontakt beginnt mit der ersten eintreffenden Motorspur
einen Block von acht lokalen Messungen. Bei der Auswertung nach 12 µs
zählt die Antwort bei 5 µs, auch in einer Pause. Die getrennte passive
Beobachtung bei 15 µs kann wie in E-36 eine Prognose erneut aussetzen.
Seien \(a\) die eindeutigen Treffer der eigenen Zielzelle während
einer Handlung und \(b\) ihre Aktivierungen in den Pausen. Bei einer
Doppelantwort zählt in einer Handlung kein Treffer, in einer Pause
zählt jeder betroffene Sensor. Im ausgeglichenen Block ist

\[
\widehat\Delta = \frac{a}{4}-\frac{b}{4},\qquad
4-(a-b)=(4-a)+b .
\]

Die rechte Seite zählt ausgefallene eindeutige Treffer und zusätzliche
Pausentreffer. Wir erlauben **eine** solche Abweichung. Das ergibt die
vorab gewählte Schwelle \(a-b\geq 3\). Nur bei vier gemessenen
Handlungen in acht Besuchen darf die Stärke von 0,25 auf 1,25 steigen.
Ansonsten bleibt der Kontakt offen und kann einen neuen Block beginnen.
Die Vergleichsregel ignoriert die Pausentreffer und verlangt \(a\geq3\)
bei demselben Blockumfang. Eine Entscheidung vor dem achten Messwert
würde den Vergleich durch unterschiedliche Beobachtungszeiten verzerren.

## Prüfplan

1. Bei direktem Rücklauf prüfen wir alle 16 festen Zuordnungen von A
   und B. Nur eine eindeutige Antwort soll ab Besuch 9 eine passende
   Frühprognose auslösen und weitere Handlungen unterdrücken.
2. Ohne direkten Weg erhalten beide Kontexte dieselbe vorab festgelegte
   Folge am selben Sensor. Wir prüfen alle 256 binären Folgen von acht
   Besuchen, beide Sensoren, beide Zuordnungen der Verzögerungen und
   beide Lernregeln. Die letzten vier Besuche bleiben frei von
   Fremdreizen. Alle Eingaben stehen vor dem einzigen Aufruf von
   `run_until` fest. Auswertung und Sollvergleich folgen danach.
3. **Häufigkeitskontrolle.** Unter den 70 Folgen mit vier Signalen kann
   bei vier Handlungen nur vollständige Übereinstimmung die Schwelle
   erreichen. Ein vertauschter Treffer erzeugt zwei Abweichungen. Bei
   allen 256 Folgen sind die passende Folge und ihre acht Varianten
   mit einem einzelnen Fehler zulässig. Da sich die beiden Rhythmen an
   vier Stellen unterscheiden, kann keine gemeinsame Folge beide
   bestätigen. Die Vergleichsregel lässt pro Rhythmus 17 von 70 und
   80 von 256 Folgen zu.
4. Wir prüfen Daueraktivität, fehlende Motorspur, fehlende verzögerte
   Hemmung, eingefrorene Plastizität und eine anfängliche Fehlprognose
   mit zwei passiven Widersprüchen. Ein zusätzlicher Rückweg über das
   erregende Relais soll bei gleicher Gesamtlaufzeit und Zielaktivität
   vom direkten Weg ununterscheidbar bleiben.

### Nachträgliche Gegenproben

Nach der ersten Auswertung verschieben wir bei gleichbleibender
Verschaltung nur die beiden passiven Widersprüche für A um einen
Besuch. In beiden Läufen startet A mit der Prognose X. Der erste
Prüfimpuls sollte nun bei Besuch 3 oder 4 entstehen. Ein echter
Rücklauf zu Y sollte beiden Verschiebungen folgen. Ein unabhängiger,
periodischer Reiz bei den Besuchen 3, 4, 7, 8, 11 und 12 passt nur
zum früheren Start. Beide acht Besuche langen Prüfblöcke enthalten
genau vier dieser Reize. B soll seine Prognose Y unverändert behalten.

Außerdem prüfen wir, ob zwei **verschiedene** vorab festgelegte
Fremdverläufe, je einer für A und B, die beiden direkten Wege im
gleichzeitigen Versuch vollständig imitieren können.

Zur Abschätzung des Preises der Selektivität überlagern wir danach
den echten Y-Rücklauf mit jeder der 256 Hintergrundfolgen an Y oder
an X. Bei zusätzlichen Y-Ereignissen bleiben vier aktive Treffer.
Höchstens ein weiterer Y-Treffer in den vier Pausen ist erlaubt.
Bei zusätzlichen X-Ereignissen geht dagegen für jede Doppelantwort
ein aktiver Y-Treffer verloren. Pro Rhythmus erwarten wir in beiden
Fällen \((1+4)\cdot16=80\) bestätigte Y-Prognosen mit Pausenvergleich.
Ohne Abzug der Pausentreffer erwarten wir 256 bei Y-Hintergrund und
80 bei X-Hintergrund. Die Anzahl zusätzlicher Eingaben ist hier
festgelegt. Zeitgleiche Eingaben an dasselbe Ziel können zusammen
einen einzigen Spike ergeben.

## Ergebnisse

**Die Pausen lieferten zusätzliche Information über das Hintergrundsignal.**
Der Preis war eine geringere Empfindlichkeit für echte Rückmeldungen,
wenn derselbe Sensor auch ohne Handlung häufig aktiv war.

### Eigene Prüfimpulse

Die beiden Motoren erzeugten die vorhergesagten Rhythmen. Bei allen
16 direkten Zuordnungen stimmten die motorischen und sensorischen
Zeitreihen sowie die Endzustände mit dem Prüfplan überein. Bei je
einem eindeutigen Ziel gab es vier Impulse pro Kontext. Die Kontakte
änderten sich bei 524 und 556 µs. Ab Besuch 9 sagte das Netz das Ziel
voraus und stellte die Handlungen ein. Fehlende und doppelte Antworten
ließen die Frage offen. Dann feuerte der betreffende Motor sechsmal
in zwölf Besuchen.

| Besuch im ersten Block | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Motor A | 1 | 1 | 0 | 0 | 1 | 1 | 0 | 0 |
| Motor B | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 |
| Beispiel eines gemeinsamen Fremdreizes | 1 | 1 | 0 | 0 | 1 | 1 | 0 | 0 |

Im Beispiel ergab sich für A ein Wert von \(4-0=4\), für B ein
Wert von \(2-2=0\). Nur A übernahm die falsche Zuordnung. Der Tausch
der beiden Verzögerungen vertauschte die Entscheidung.

### Fremdsignale ohne direkten Weg

Alle 2.048 Läufe stimmten mit der vorab berechneten Entscheidung
überein. Für jede Kombination aus Ziel und Zuordnung der Verzögerungen
ergaben sich dieselben Anzahlen. Die Spalten unterteilen die Folgen
nach den Kontexten, die den Fremdreiz als Vorhersage übernahmen.

| Folgen | Regel | Keiner | Nur A | Nur B | Beide | Je Kontext |
|---|---|---:|---:|---:|---:|---:|
| Vier Signale | Nur aktive Treffer | 40 | 13 | 13 | 4 | 17/70 |
| Vier Signale | Mit Pausenabzug | 68 | 1 | 1 | 0 | 1/70 |
| Alle | Nur aktive Treffer | 140 | 36 | 36 | 44 | 80/256 |
| Alle | Mit Pausenabzug | 238 | 9 | 9 | 0 | 9/256 |

Bei genau vier Signalen hätte auch eine strengere Forderung von vier
aktiven Treffern dieselbe Wirkung. Der eigenständige Beitrag der
Pausen zeigt sich über verschiedene Signalhäufigkeiten hinweg.
Die Regel akzeptierte drei echte Treffer ohne Pausenaktivität. Sie
verwarf vier aktive Treffer bei Daueraktivität. Eine Schwelle allein
auf der Zahl aktiver Treffer kann diese beiden Entscheidungen nicht
gleichzeitig liefern.

### Echte Rückmeldung mit zusätzlichem Hintergrund

Die 1.024 Mischversuche ergaben die folgenden Zahlen **richtiger**
Bestätigungen je Kontext bei einem direkten Rückweg zu Y.

| Zusätzliche Eingaben | Nur aktive Treffer | Mit Pausenabzug |
|---|---:|---:|
| Y, alle Folgen | 256/256 | 80/256 |
| Y, genau vier Eingaben | 70/70 | 17/70 |
| X, alle Folgen | 80/256 | 80/256 |
| X, genau vier Eingaben | 17/70 | 17/70 |

Bei zusätzlicher Aktivität an Y blieben mit Pausenabzug 176 von
256 echten Zuordnungen je Kontext ungeklärt. Aktivität an X störte
beide Regeln gleich häufig durch mehrdeutige aktive Antworten.
Keine der beiden Regeln bestätigte X. Die Zahlen sind vollständige
Aufzählungen der gewählten Reizfolgen. Die tatsächliche Verteilung
der Reize in einem größeren Gewebe ist unbekannt.

### Verschiebung des Prüfstarts bei unveränderter Verschaltung

| Rücklauf für A | Erste Handlung | Treffer in Handlungen | Treffer in Pausen | Prognose nach dem Block |
|---|---:|---:|---:|---|
| Direkt | Besuch 3 | 4 | 0 | Y |
| Direkt | Besuch 4 | 4 | 0 | Y |
| Periodischer Fremdreiz | Besuch 3 | 4 | 0 | Y, falsch |
| Periodischer Fremdreiz | Besuch 4 | 2 | 2 | offen |

Bei verschobenem Start löste das Netz im letzten Fall bei Besuch 12
bereits die erste Handlung des nächsten Blocks aus. Im zweiten Kontext
blieb Y durchgehend bestätigt. Im ersten Test der Korrektur erwartete
die Auswertung für den alten X-Kontakt den Zustand Leer wie in E-36.
Die neue Regel stärkt nur den siegreichen Kontakt. Der alte Kontakt
behält bei Stärke 0,25 die Markierung Ausgesetzt. Wir haben die
Zustandsprüfung entsprechend berichtigt. Die gemessenen Gewichte
und Handlungen blieben dabei unverändert.

### Grenzen der Identifikation

* Bei direktem Weg zu Y, bei einem ebenso schnellen indirekten Weg
  über das erregende Relais und bei zwei passend vorab festgelegten
  Fremdverläufen waren alle erfassten Größen identisch. Jeder Motor
  feuerte viermal. Das Netz gab insgesamt 272 Spikes ab. Die
  unterschiedlichen Rhythmen schützen gegen einen **gemeinsamen**
  Verlauf nur insoweit, als dieser nie beide Kontexte gleichzeitig
  täuschen kann. Jeder Kontakt entscheidet weiterhin für sich.
* Ohne Motorspur oder mit eingefrorener Plastizität blieben die
  Gewichte trotz echtem Rücklauf unverändert. Ohne verzögerte Hemmung
  feuerten beide Motoren bei allen zwölf Besuchen. Die notwendige
  Balance von vier Handlungen und vier Pausen kam nicht zustande.
* Ein Motor kann schon nach einem einzigen passenden Block eine
  falsche Zuordnung festschreiben. Unter der zusätzlichen Annahme,
  dass bei fehlendem direktem Weg die 256 binären Fremdverläufe eines
  Sensors in jedem Block gleich wahrscheinlich und zwischen Blöcken
  unabhängig sind, beträgt die Wahrscheinlichkeit mindestens einer
  Fehlbestätigung für einen offenen Kontext nach \(N\) Blöcken
  \(1-(247/256)^N\). Ohne passive Widersprüche bleibt dieser Fehler
  bestehen. Nach 20 Blöcken ergibt das rechnerisch rund 51,1 Prozent.
  Diese bedingte Rechnung ist keine Langzeitmessung.

## Formalisierung und nächste Frage

Lean beweist die diskrete Motorbedingung, die beiden Rhythmen, die
Schranke von einer Abweichung, die eindeutige passende Folge unter
den 70 gleich häufigen Folgen sowie den Ausschluss einer gemeinsamen
Bestätigung bei den beiden Rhythmen. Auch bei Doppelantworten können
die zwei Ziele desselben Kontexts in einem ausgeglichenen Block
nicht beide neu bestätigt werden. Die Aussagen gelten für das
diskrete Modell. Die Zeitfenster und die Zuverlässigkeit der
Motorspur wurden im Ereigniskern für die beschriebenen Fälle geprüft.

Die neue Regel benötigt je offenem Kontakt drei kleine Zähler für
Messungen, Handlungen und Differenz sowie insgesamt zwei weitere
feste Kanten gegenüber E-36. Die Differenz beeinflusst die
Übertragungsstärke erst am Blockende. Der Prüfstart kann sich durch
Widersprüche verschieben. Die Verzögerungen selbst sind vorgegeben.

**Nächster kleiner Test.** Kann derselbe Kontext vor dem Festschreiben
einer Prognose den eigenen Prüfrhythmus wechseln? Ein unveränderter
periodischer Fremdreiz sollte dann seltener durchkommen. Wiederholte
Fehlbestätigungen und übersehene echte Antworten müssen bei gleicher
Zahl von Messungen und Handlungen gemeinsam ausgewertet werden.

## Reproduktion

```bash
cargo test --manifest-path NERVA/Cargo.toml --release --example endogenous_probe --locked --offline
cargo run --manifest-path NERVA/Cargo.toml --release --example endogenous_probe --locked --offline -- --pauses
(cd NERVA_Math && lake build +Research.LocalDynamics)
```

Das JSON enthält `worlds`, `background`, `controls`, `onset` und
`direct_plus_background`. Das niedrigste Bit einer Reizfolge gehört
zum ersten Besuch. Die Masken 0, 1, 2 und 3 bezeichnen keine Antwort,
X, Y und beide. Die Zeitreihe `active` erfasst das Antwortfenster
auch in Pausen. In den Häufigkeitstabellen bezeichnet die Reihenfolge
keiner, nur A, nur B, beide die bestätigenden Kontexte.

Alle 15 Tests des Beispiels bestanden lokal und in einer separaten
Kopie des NERVA-Stands `8b50933` mit denselben drei Beispieldateien.
Beide Läufe lieferten bytegleiches JSON. Die lokalen Ausgaben für
E-35 und E-36 blieben gegenüber den vorherigen Messungen bytegleich.
