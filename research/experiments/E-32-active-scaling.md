# E-32 · Aktive Auswahl im Netz und beim Tokenlernen

[E-31](E-31-active-information.md) ·
[Lean](../lean/Research/LocalDynamics/ActiveScaling.lean) ·
[Ereigniskern](../../../NERVA/examples/active_scale.rs) ·
[Tokenversuch](../../../Nerva_Tokens/examples/active_information/experiment.rs)

## Vor der Messung

Wir trennen zwei Fragen. Wie weit trägt die E-31-Regel bei vielen
Sensoren mit gemeinsamen Ausgängen? Hilft die Auswahl nach der Anzahl
widersprüchlicher Vorhersagen beim Training realer Tokenmodelle?

### A · Verbundene Spiking-Netze

Jeder Sensor j hat eine eigene Menge Cⱼ mit nⱼ möglichen Wirkwegen
einschließlich „kein Weg“. Ein Impuls a deckt dort qⱼ mögliche Wege
mit unterscheidbaren Laufzeiten auf. Der Gesamtgewinn ist

```text
G(a) = Σⱼ qⱼ (2 nⱼ − qⱼ − 1) / 2.
```

`ActiveScaling.total_gain_preserves_and_shrinks` beweist für korrekte
Vorhersagen bei enthaltener Wahrheit, dass ein positiver Gesamtgewinn
die Summe der Kandidatenzahlen strikt senkt und jede wahre Hypothese
erhält. `visible_drive_can_disagree` zeigt, dass die Addition der
ungewichteten Antriebe aus E-31 eine andere Aktion bevorzugen kann.
Das Kriterium zählt lokale Paare. Es setzt keine statistische
Unabhängigkeit der Sensoren voraus.

Wir erhöhen die Sensorzahl von 4 über 16, 64, 256, 1.024 und 4.096
auf 16.384. Dazu gehören 2, 4, 8, 16, 32, 64 und 128 Prüfports.
Jeder Sensor hat zwei bis vier mögliche Eingangsports mit je drei
Laufzeiten, höchstens eine starke Kante und eine Verbindung zum
nächsten Sensor im Ring. Bei Schwelle 1 haben starke Kanten Gewicht
1 und schwache Kanten einschließlich Ring Gewicht 1/4. Wir nutzen
die Seeds 17, 37 und 91. Ausgewählt wird nach Gesamtgewinn, einfacher
Antriebssumme oder fester Portreihenfolge. Der Lerner sieht mögliche
Ports und beobachtete Spikezeiten. Die tatsächliche Belegung bleibt
der Auswertung vorbehalten.

Vor der nächsten Größe müssen alle drei Verfahren bei vollem Budget
alle Zielzellen korrekt zuordnen. Nach dem halben Portbudget messen wir
die Zahl bereits eindeutiger richtiger Zuordnungen. Eine getrennte
Gegenprobe mit Ringgewicht 1 und begrenztem Zeitfenster untersucht,
wann indirekte Antworten die Annahme eines einzelnen Wegs verletzen.

### B · Tokenmodell

Ein Zeichenpräfix ist eine mögliche Anfrage. Die Antwort ist das nächste
Zeichen im Korpus. Drei Instanzen desselben Modelltyps mit den Seeds
17, 37 und 91 geben je ihre wahrscheinlichste Fortsetzung ab. Zwischen
ihren drei Stimmen gibt es 0, 2 oder 3 ungleiche Paare
(`ActiveScaling.ordered_gain_for_three`). Der Gewinn ordnet die Präfixe.
Das wahre Zeichen wird erst beim anschließenden Training verwendet.
Vorhersagen können gemeinsam falsch liegen. Die Ausschlussgarantie aus
Teil A gilt hier nicht.

Pro Arm und Modell verwenden wir vier Runden mit jeweils 32 frischen
Kandidaten, acht ausgewählten Zielen und zwei Updates zu vier Zeilen.
Das Budget beträgt 32 Zielzeichen je Modell. Bei positiver und bei
fehlender Uneinigkeit entscheidet unter Gleichständen eine gemeinsame
Zufallsreihenfolge. Die Zufallskontrolle verwendet die ersten acht
derselben Reihenfolge. Die drei Modelle jedes Arms lernen auf denselben
ausgewählten Beispielen. Das aktive Verfahren bezahlt die zusätzliche
Vorwärtsrechnung für die Auswahl.

Disjunkte Neunerfenster aus `pg514.txt` liefern je acht Kontextzeichen
und ein Ziel. Die Prüfung umfasst je 64 separate Fenster aus `pg55.txt`
und `pg16.txt`. Die Startwerte der Stichproben sind 311, 312 und 313.
Die Daten stammen aus dem lokalen Verzeichnis `gutenberg-prose`.
Wir testen die vorhandenen Zeichen-Checkpoints und das direkte
`NeuralTokenModel` mit wachsender Zellzahl, vier ausgehenden Kanten je
Zelle und dem üblichen Schreibmechanismus aus `train_neural`. Neue
Modelle erhalten zuvor dieselben acht kleinen Aufwärmupdates auf
`pg11.txt`. Die Archive bleiben unverändert.

Primär vergleichen wir die mittlere negative Log-Wahrscheinlichkeit
(NLL in Nat pro Zielzeichen) nach dem Training mit Zufall und dem
Ausgangsmodell. Zusätzlich zählen wir richtige Erstwahlen. Kleinere
NLL ist besser. Für die nächste Größe verlangen wir korrekte Zell-
und Kantenzahl, gleiche Startwerte und Zielbudgets sowie endliche
Vorhersagen und Verluste. Einen Vorteil durch die aktive Auswahl
berichten wir nur bei niedrigerer Test-NLL gegenüber Zufall.

### Erweiterung nach der ersten Stufenfolge

Nach den vollständigen Zuordnungen bis 16.384 Sensoren prüfen wir mit
denselben Kriterien zusätzlich 65.536 und 262.144 Sensoren bei 256 und
512 Prüfports. Für das direkte Tokenmodell sind die Größen 128, 512,
2.048, 8.192 und 32.768 Zellen vorgesehen. Die Zellzahl beschreibt
die Größe eines einzelnen Modells. Die drei Stimmen stammen aus drei
getrennten Graphen. Die ursprünglichen Zeichenarchive enthalten je
3.072 Zellen und 73.728 Synapsen.

### Nachträgliche Kontrolle für die Archive

Nach den acht Updates war die Test-NLL beider Arme höher als vor dem
Lernen. Der ursprüngliche Archivlauf nutzte 96 Vorhersageziele je
Update. Unser Versuch verwendet nur vier. Als getrennte Kontrolle
laden wir für jeden Seed das unveränderte Archiv erneut und fassen
die **gleichen 32 bereits ausgewählten Ziele** in einem einzigen
Update zusammen. Die Frage ist, ob der Verlustanstieg dann geringer
ausfällt. Die Reihenfolge und der Inhalt der Anfragen stammen aus
dem Hauptversuch. Die Kontrolle überprüft den Einfluss der Bündelung.
Sie ist kein zweites unabhängiges Auswahlverfahren.

### Nachträgliche Kontrolle für Präfixe und Gleichstände

Zwei der 384 Testfenster teilen ihr Präfix mit dem jeweiligen Pool.
Wir wiederholen die Messung mit identischer Ziehung und überspringen
beim Test alle achtstelligen Präfixe aus dem Pool und dem Aufwärmsatz.
Dazu ziehen wir aus dem jeweiligen Testbuch in derselben Reihenfolge
weiter, bis wieder 64 Beispiele pro Buch vorliegen. Die Auswahl der
Trainingsbeispiele erhält keinerlei Zugriff auf die Testdaten.

Bei 2.048 bis 32.768 Zellen lagen im Hauptversuch alle drei Erstwahlen
immer auseinander. Deshalb testen wir auf dem bereinigten Testsatz eine
zusätzliche Ordnung der Präfixe. Für die drei vorhergesagten
Zeichenverteilungen p, q und r verwenden wir

```text
D = (‖p − q‖² + ‖p − r‖² + ‖q − r‖²) / 2.
```

Auf sicheren Einzelvorhersagen zählt D wieder die ungleichen Paare.
Gleiche Verteilungen ergeben null, auch wenn sie sehr unsicher sind.
Wir prüfen zuerst, ob sich die erworbenen Ziele gegenüber Zufall
überhaupt ändern, dann, ob die Test-NLL sinkt. Wir verändern weder
die Lernregel noch die Modellgröße innerhalb eines Vergleichs.
Dieser Zusatz ist explorativ und verwendet dieselben Stichproben.

### Wiederholung auf weiteren Ziehungen

Unter den zuerst ausgewerteten Stufen bis 8.192 Zellen hatte der
Verteilungsvergleich bei 2.048 Zellen den größten mittleren Abstand
zugunsten der aktiven Auswahl. Vor weiteren Messungen legen wir für
diese Größe die Ziehungen 401 bis einschließlich 410 fest. Wir
verwenden erneut getrennte Präfixe, dieselben vier Bücher und dieselben
Modellseeds. Primärer Messwert ist pro Ziehung die über die drei
Mitglieder gemittelte Test-NLL mit Verteilungsvergleich minus Zufall.
Wir berichten den Mittelwert und die Zahl der Ziehungen mit negativem
Vorzeichen getrennt von der ursprünglichen Stichprobe. Das prüft die
Empfindlichkeit gegen die Fensterwahl innerhalb dieses Korpus.

## Ergebnisse

### A · Netzgröße und Aufwand

Die Tabelle zeigt den Anteil der **eindeutig richtig** bestimmten
Sensoren nach der Hälfte der Prüfimpulse, jeweils über die drei Seeds
summiert. Offene Fälle zählen im Nenner mit.

| Sensoren | Ports | feste Folge | Antriebssumme | Paargewinn |
|---:|---:|---:|---:|---:|
| 4 | 2 | 33,33 % | 33,33 % | 33,33 % |
| 16 | 4 | 47,92 % | 47,92 % | 43,75 % |
| 64 | 8 | 40,63 % | 48,44 % | 44,27 % |
| 256 | 16 | 43,75 % | 47,01 % | 45,96 % |
| 1.024 | 32 | 41,73 % | 44,63 % | 44,24 % |
| 4.096 | 64 | 41,04 % | 42,86 % | 41,80 % |
| 16.384 | 128 | 40,67 % | 43,12 % | 42,47 % |
| 65.536 | 256 | 41,14 % | 42,64 % | 42,28 % |
| 262.144 | 512 | 41,18 % | 42,36 % | 42,09 % |

Alle 81 Durchläufe mit schwachem Ring erhielten die Wahrheit und
erreichten 100 % erst nach Prüfung des letzten Ports. Auf der größten
Stufe enthält jeder Graph einschließlich Ports **262.656 Neuronen**
und je nach Seed 1.048.082 bis 1.048.880 Synapsen. Von 786.432
Zuordnungen über alle drei Seeds waren nach 256 Impulsen pro Graph
bei fester Folge 323.885, bei Antriebssumme 333.102 und bei Paargewinn
330.991 korrekt bestimmt.

| Größte Stufe, drei Seeds | Ereignisse nach 256 Impulsen je Graph | richtige Zuordnungen je 1.000 Ereignisse | Zeit bei vollem Budget |
|---|---:|---:|---:|
| feste Folge | 1.470.805 | 220,21 | 15,21 s |
| Antriebssumme | 1.498.450 | 222,30 | 19,20 s |
| Paargewinn | 1.496.394 | 221,19 | 19,46 s |

Die beiden adaptiven Verfahren erreichten bei gleicher Impulszahl
mehr Sensoren und verarbeiteten dabei auch mehr Ereignisse. Bei voller
Prüfung waren es jeweils 2.941.452 Ereignisse. Die Laufzeit umfasst
die Auswahl und die Auswertung im Rust-Programm auf der CPU. Es gibt
hier weder einen Zeitgewinn noch einen Beleg für geringeren Energiebedarf.
Der Paargewinn misst die Trennung von Kandidatenpaaren. Eine Aktion
mit maximalem Paargewinn muss die Zahl sofort gelöster Sensoren
nicht maximieren.

**Gegenprobe.** Bei Ringgewicht 1, acht Ports, 64 Sensoren und Seed 17
blieben nach acht Impulsen 24 korrekte, drei falsche und 37
widersprüchliche Zuordnungen. In 40 Fällen war die Wahrheit entfernt.
Jede Prüfung startete aus einem frischen Netzzustand. Am Ende der
jeweils drei beobachteten Mikrosekunden standen über alle Prüfungen
noch 48 Ereignisse aus. Eine indirekte Antwort kann im Fenster eine
direkte vortäuschen. Der Lean-Satz verlangt eine zur wahren Hypothese
passende Beobachtung. Die Gegenprobe verletzt diese Annahme.

### B · Tokenmodell im Hauptversuch

Die NLL ist der Mittelwert über drei Ziehungen und drei Einzelmodelle.
Alle Modelle sehen je Ziehung dieselben 128 Prüfziele. Die
Trefferzahlen beziehen sich auf insgesamt 1.152 Einzelvorhersagen je
Arm. Die Überschneidung zählt die gemeinsam ausgewählten Positionen
nur einmal pro Komitee, also bei drei Ziehungen höchstens 96.

| Modell und Zellen | vorab | Zufall | Paarzahl | Treffer Zufall / Paarzahl | gleiche Ziele |
|---|---:|---:|---:|---:|---:|
| Direkt 128 | 3,84406 | 3,82960 | 3,83008 | 63 / 67 | 93 |
| Direkt 512 | 3,84013 | 3,82915 | 3,82915 | 81 / 81 | 96 |
| Direkt 2.048 | 3,83380 | 3,80847 | 3,80847 | 81 / 81 | 96 |
| Direkt 8.192 | 3,83538 | 3,81609 | 3,81609 | 5 / 5 | 96 |
| Direkt 32.768 | 3,84821 | 3,84112 | 3,84112 | 1 / 1 | 96 |
| Archiv 3.072 | 2,27126 | 3,35817 | 3,62216 | 268 / 252 | 42 |

Ab 2.048 Zellen hatten in jeder Größe alle 384 geprüften Präfixe
drei verschiedene Erstwahlen. Die stabile Sortierung behielt dadurch
die ursprüngliche Zufallsreihenfolge bei. Bei 512 Zellen hatten drei
Präfixe zwei ungleiche Paare, ohne die Auswahl zu verändern. Bei
32.768 Zellen benötigte das Komitee für Auswahl und acht Updates im
Mittel 25,04 s gegenüber 8,09 s bei Zufall, jeweils ohne Laden,
Aufwärmen und Prüfung. Die Erstwahl lieferte auf keiner Stufe eine
niedrigere mittlere Test-NLL als Zufall.

**Archive.** Pro Modell wurden 32 neue Zeichen als Lernziele verwendet.
Acht Updates zu je vier Zielen erhöhten den Testverlust aller neun
Kombinationen aus Modell und Ziehung in beiden Armen. Ein einziges
Update mit denselben Zeilen ergab 2,27815 Nat für Zufall und 2,27677
für die Paarzahl. Das dämpft den Verlustanstieg deutlich. In dieser
Kontrolle ändern sich sowohl die Batchgröße als auch die Zahl der
Optimiererschritte. Die Wirkung einer einzelnen Ursache bleibt offen.

### C · Getrennte Präfixe und vollständige Verteilungen

Bei den Ziehungen 312 und 313 ersetzte der Filter je ein Präfix aus
`pg55.txt`. Bei 311 sowie im zweiten Testbuch musste er keines ersetzen.
Beide Überschneidungen stammten aus dem Anfragepool. Das Vortraining
der Archive lässt sich mit diesem Filter nicht rückwirkend ändern.

Die Spalte **D** verwendet den Abstand der drei per Softmax
berechneten Verteilungen über alle 47 Zeichen. Lean zeigt in
`component_disagreement_variance` die Äquivalenz zum 1,5-Fachen der
Summe der quadratischen Abweichungen vom Komiteemittel.
`token_disagreement_zero_iff` charakterisiert die Übereinstimmung
und `token_disagreement_one_hot` den Grenzfall der Einzelvorhersagen.
Die beiden Auswahlverfahren sehen jeweils genau dieselben Kandidaten
vor Offenlegung des Zielzeichens. Sie entwickeln ab der ersten Auswahl
eigene Modellzustände.

| Modell und Zellen | NLL Zufall | NLL Paarzahl | NLL D | D minus Zufall | gleiche Ziele D / Zufall von 96 |
|---|---:|---:|---:|---:|---:|
| Direkt 128 | 3,82987 | 3,83035 | 3,83150 | +0,00163 | 26 |
| Direkt 512 | 3,82935 | 3,82935 | 3,82010 | −0,00925 | 21 |
| Direkt 2.048 | 3,80892 | 3,80892 | 3,79627 | −0,01265 | 24 |
| Direkt 8.192 | 3,81652 | 3,81652 | 3,81421 | −0,00231 | 19 |
| Direkt 32.768 | 3,84108 | 3,84108 | 3,84235 | +0,00127 | 21 |
| Archiv 3.072 | 3,39176 | 3,64931 | 4,01288 | +0,62113 | 23 |

Die Verteilungen verändern die Auswahl in jeder Größe. In den
mittleren drei Stufen liegt die NLL in allen drei Ziehungen unter
Zufall. Bei 128 und 32.768 Zellen sowie im Archiv ist der Mittelwert
höher. Bei getrennten Präfixen erreicht das unveränderte Archiv
2,27424 Nat. Das gebündelte Update ergibt 2,28210 bei Zufall, 2,28041
bei der Paarzahl und 2,28342 bei D. Auch hier erzielt das unveränderte
Archiv das beste Ergebnis.

**Zehn weitere Ziehungen mit 2.048 Neuronen.** D und Zufall wählten
84 von 320 Zielpositionen gemeinsam. Gegenüber Zufall sank die NLL in
acht von zehn Ziehungen. Der Mittelwert fiel von 3,80575 auf 3,80171
Nat, also um **0,00404 Nat je Zeichen**. Die Änderungen pro Ziehung in
der Reihenfolge 401 bis 410 betrugen

```text
−0,00431  −0,00112  +0,00347  −0,00857  −0,00249
−0,01146  +0,00090  −0,00350  −0,00336  −0,00994
```

Der Effekt hängt stark vom Modellseed ab. Für 17, 37 und 91 ergeben
sich im Mittel −0,01099, +0,00049 und −0,00162 Nat. Die Zahl der
richtigen Erstwahlen fiel von 274 auf 272 bei 3.840 Vorhersagen. Das
Komitee benötigte für Auswahl und Training im Mittel 1,49 s gegenüber
0,45 s bei Zufall. Die kleine Verbesserung der Wahrscheinlichkeit des
richtigen Zeichens hat sich noch nicht in mehr Erstwahl-Treffern oder
einer Zeitersparnis niedergeschlagen.

## Einordnung

* **Identifikation im Netz.** Die bedingte Ausschlussgarantie aus
  E-31 trägt bis zur größten untersuchten Skala. Die einfache
  Antriebssumme erreichte bei halbem Budget in den großen Netzen
  mehr eindeutige Lösungen als der Paargewinn. Die Ports sind bekannt,
  alle Neuronen exzitatorisch und alle Zeitfenster vollständig messbar.
  Die schwache Rekurrenz löst allein keinen Spike aus. Die Simulation
  verwendet `NoPlasticity` und feste Gewichte. Ein Rust-Programm wählt
  die Prüfimpulse aus den verbleibenden Hypothesen.
* **Übertragung.** Beim Tokenmodell wird die Auswahl der Lernbeispiele
  übertragen. Der nächste Buchstabe ist eine gelieferte Referenz. Das
  Modell verändert die Textumwelt durch die Anfrage nicht. Der Versuch
  zeigt weder autonomes Handeln noch die Identifikation kausaler
  Zusammenhänge in Sprache. Die vorhandenen Lernverfahren bleiben
  erhalten. Ein Ersatz für STDP ist damit nicht belegt.
* **Grenzen.** Das direkte Modell ist nur kurz aufgewärmt. Eine
  Gleichverteilung über 47 Zeichen hätte eine NLL von rund 3,85015 Nat.
  Besonders die großen direkten Modelle liegen nahe daran. Die Archive
  haben eine andere Vorgeschichte und Architektur. `pg514.txt` war
  historisch Validierungstext, die beiden Prüfbücher gehörten bereits
  zum bisherigen Testbestand. Ziehungen können dieselben Textstellen
  enthalten. Die drei Mitglieder eines Komitees teilen ihre Anfragen.
  Weder die 1.152 noch die 3.840 Vorhersagen sind unabhängige Versuche.
* **Entscheidung.** D ist bei 2.048 Zellen ein Kandidat für einen
  weiteren kleinen Vergleich mit neuen Modellseeds und anderen Texten.
  Das nächste Kriterium ist ein Vorteil bei gleichem Rechenbudget.
  Die aktuelle Evidenz reicht für eine Umstellung des Standardtrainings
  oder einen Langzeitlauf in der Debian-VM nicht aus.

## Reproduktion

Der [Runner](run_active_scaling.py) benötigt Python mit
`tarfile`-Datenfilter, Cargo mit lokalem Abhängigkeitscache, Git und
die vier lokalen Korpustexte sowie die drei unveränderten Dateien
`char-4096-{17,37,91}/training.nt`. Die 4.096 im Namen stehen für
Trainingsschritte. Der Standardpfad ist
`stuff/Messungen/token-text/gutenberg-prose` im Projektverzeichnis.

Aus dem Projektverzeichnis mit einem neuen Ausgabeordner starten.

```bash
python3 NERVA_Math/research/experiments/run_active_scaling.py .nerva-runs/e32-repeat
python3 NERVA_Math/research/experiments/run_active_scaling.py --summarize .nerva-runs/e32-repeat
(cd NERVA_Math && lake build +Research.LocalDynamics)
```

Der Runner extrahiert die Rust-Quellen mit `git archive` in ein
temporäres Verzeichnis und kopiert nur die Versuchsprogramme hinein.
Er verwendet für Ereigniskern und Archiv NERVA `ff9e408` und
Nerva_Tokens `627da2f`, für das direkte Modell NERVA `265b7d1` und
Nerva_Tokens `a2f09f2`. Die vollständigen Referenzen stehen im
Skript. Der ursprüngliche Archivlauf nutzte lokal `11f0935`. Der
veröffentlichte Vorgänger `ff9e408` enthält dieselben Bibliotheksquellen
und Cargo-Dateien. Die beiden Stände unterscheiden sich nur in drei
anderen Beispielprogrammen. Die beiden Tokenstände brauchen verschiedene
Einstiegspunkte und verwenden dieselbe Auswahl und Auswertung.
`--jobs 1` führt die Ziehungen nacheinander aus. Die gemessenen
CPU-Zeiten sind Orientierungswerte bei parallel laufenden Ziehungen.

`network.json` enthält die Netzläufe je Seed, `tokens.tsv` alle 405
Einzelzeilen einschließlich der Kontrollen und `summary.json` die
Zusammenfassung. `--summarize` prüft die gespeicherten Rohdaten und
schreibt die beiden Auswertungen erneut. In der TSV wiederholen sich
Komiteezeiten, Histogramme und Überschneidungen für alle drei Mitglieder.
Die Histogramme zählen auch bei D die ungleichen Erstwahlpaare.
`_pooled` kennzeichnet die Neuberechnung mit dem gemeinsamen Update.
