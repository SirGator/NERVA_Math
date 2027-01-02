# E-33 · Welche Zeichen sollte ein einzelnes Modell erfragen?

[E-32](E-32-active-scaling.md) ·
[Lean](../lean/Research/LocalDynamics/IntrinsicUncertainty.lean) ·
[Versuch](../../../Nerva_Tokens/examples/active_information/single.rs) ·
[Ausführung](run_intrinsic_uncertainty.py)

## Frage und Herleitung vor der Messung

Bei E-32 war der Vorteil von drei Modellen klein und stark von einem
Modellseed abhängig. Kann ein einzelnes Modell aus seinen eigenen
Ausgangsaktivitäten ermitteln, für welche Präfixe das nächste Zeichen
besonders nützlich wäre?

Sei p die Softmax-Verteilung eines Modells über 47 Zeichen. Zwei
unabhängige Ziehungen aus p unterscheiden sich mit Wahrscheinlichkeit

```text
U(p) = Σₖ pₖ (1 − pₖ) = 1 − Σₖ pₖ².
```

Der Anteil eines Zeichens wird aus seiner eigenen normierten Aktivität
berechnet. Das Summieren erfordert weder eine zweite Vorhersage noch
einen weiteren dauerhaften Zustand. Für eine sichere Vorhersage ist
U = 0, bei Gleichverteilung U = 46/47. Derselbe Ausdruck ergibt sich
für die erwartete quadrierte Länge des Fehlers p − eᵧ am Ausgang,
wenn y aus p stammt. Ob die wirkliche Textverteilung p entspricht und
ob ein großer erwarteter Fehler dem Lernen hilft, bleibt empirisch zu
prüfen.

Für drei Vorhersagen p, q und r und ihren Mittelwert m gilt mit dem
Verteilungsvergleich D aus E-32

```text
U(m) = (U(p) + U(q) + U(r))/3 + 2 D/9.
```

Drei identische Gleichverteilungen haben D = 0 und maximales U.
Drei verschiedene sichere Vorhersagen haben je U = 0 und D = 3.
Das trennt Unsicherheit innerhalb eines Modells vom Widerspruch
zwischen Modellen.

## Vorab festgelegter Versuch

Wir verwenden das direkte `NeuralTokenModel` mit denselben
Aktivitätsspuren, vier ausgehenden Kanten pro Neuron und derselben
Schreibregel wie in E-32. Die neuen Modellseeds sind 113, 157 und
211. Jedes Modell startet mit acht Updates zu je vier Zielzeichen
aus `pg11.txt`. Die Vorhersage erhält nur acht Präfixzeichen.
Das neunte Zeichen dient als einziges Lernziel der Zeile.

Jede Ziehung umfasst vier Runden mit je 32 Kandidaten aus `pg84.txt`.
Pro Runde werden acht Ziele erfragt und in zwei Vierergruppen gelernt.
Alle Arme sehen dasselbe Angebot. Nach der Auswahl gilt für das
Training die ursprüngliche Reihenfolge im Pool. Gleichstände behalten
die gemeinsame Zufallsreihenfolge. Jeder Einzelmodellarm wird für
jeden der drei Seeds separat ausgeführt.

| Arm | Auswahl | Updates je Modell |
|---|---|---:|
| Zufall | erste acht nach dem Mischen | 8 |
| U hoch | acht größte Werte eines einzelnen Modells | 8 |
| U niedrig | acht kleinste Werte als Gegenprobe mit gleichem Aufwand | 8 |
| D | E-32 mit drei gemeinsam auswählenden Modellen | 8 |
| Wiederholung | dieselben 32 Zufallsziele wie im ersten Arm, drei Durchgänge je Runde | 24 |

Die Wiederholung untersucht die alternative Verwendung der Rechenzeit
bei gleicher Zahl erfragter Zeichen. Drei Durchgänge orientieren sich
am in E-32 gemessenen Verhältnis von Auswahl plus Training zu reinem
Training. Wir messen die tatsächlichen Zeiten getrennt. Das ergibt
kein exakt zeitgleiches Budget. Gezählt werden im laufenden Betrieb
die Auswahl und die Updates, ohne Aufwärmen und Prüfung. Die Zeit für
D umfasst die drei benötigten Modelle. Die Einzelmodellzeiten zählen
pro Modell. Wir weisen zusätzlich den Aufwand für alle drei separaten
Läufe aus.

Die beiden Prüfbücher sind `pg1342.txt` und `pg1661.txt` mit je 64
Zielzeichen pro Ziehung. Wir teilen jedes Anfrage- und Prüfbuch vor
der Ziehung in 16 getrennte Abschnitte mit ganzen Neunerfenstern.
Ziehung 501 verwendet Abschnitt 1, Ziehung 516 Abschnitt 16. Identische
Präfixe aus Aufwärmphase und Anfragepool werden bei der Prüfung
ausgeschlossen. Alle vier Dateien stammen aus `gutenberg-scale`.

**Stufen und Entscheidung.** Mit 128 und 512 Neuronen prüfen wir
zuerst auf den Ziehungen 501–503 die technische Funktion. Gleiche
Startwerte je Seed, korrekte Graphgröße, endliche Verluste, gleiches
Anfragebudget, getrennte Präfixe und eine von Zufall abweichende
Auswahl sind Voraussetzung für den Hauptversuch. Die Hauptmessung
verwendet 2.048 Neuronen und die zehn neuen Ziehungen 504–513.

Primär zählt die Differenz der mittleren Test-NLL von U hoch und
Zufall in Nat je Zeichen, gepaart je Ziehung und gemittelt über die
drei Modellseeds. Kleinere Werte sind besser. Wir gehen auf 8.192
Neuronen mit Ziehungen 514–516, wenn der Mittelwert negativ ist,
mindestens sieben der zehn Ziehungen und mindestens zwei der drei
Seeds im Mittel profitieren. Das ist eine praktische Prüfschwelle.
Zusätzlich berichten wir richtige Erstwahlen, NLL gegenüber D und
den Kontrollen sowie den Abstand der tatsächlichen Verluste zwischen
dem oberen und unteren U-Viertel der Testpräfixe vor dem Lernen.

## Nachträgliche Kontrolle für den Kontext

Schon in den kleinen Stufen sank die NLL bei dreifachem Lernen der
Zufallsauswahl deutlich. Als Zusatzdiagnose prüfen wir deshalb bei
identisch wiederholten Läufen, ob eine passendere Zuordnung von
Präfixen zu Folgezeichen diesen Gewinn erklären kann. Wir berechnen
vor und nach dem Training die erwartete NLL bei zufälliger Vertauschung
der 64 Testziele **innerhalb jedes Buchs**. Jedes Ziel behält dabei
seine Häufigkeit. Das Mittel über alle Permutationen lässt sich ohne
zusätzliche Modellaufrufe und ohne zufällige Stichprobe bestimmen.

Für die Logits zᵢ der Zeile i ergibt sich nach Kürzen derselben
Log-Normalisierung pro Zeile der Kontextvorteil K in Nat

```text
K = NLL(vertauscht) − NLL(echt)
  = Mittel über i,j im selben Buch von [zᵢ(yᵢ) − zᵢ(yⱼ)].
```

Ein positiver Wert bedeutet bessere Vorhersagen für die tatsächlich
zugehörigen Präfixe. Bei präfixunabhängigen Logits ist K genau null.
Wir berichten die Änderung von K zusätzlich zur NLL. Diese Kontrolle
ändert weder die vorab festgelegte Entscheidung noch die Auswahl.

## Ergebnisse

### Mathematische Absicherung

Im Modul `Research.LocalDynamics.IntrinsicUncertainty` beweisen
`uncertainty_eq_sum` und `uncertainty_nonneg` die lokale Darstellung
und Nichtnegativität bei normierten Wahrscheinlichkeiten.
`expected_squared_output_change_eq_uncertainty` begründet die
Interpretation als erwartetes Fehlerquadrat.
`mixture_uncertainty_eq_mean_add_disagreement` verbindet U mit D.
`shuffled_nll_gap_eq_logit_gap` und
`prefix_independent_shuffled_nll_gap_zero` bestätigen die Kürzung für
die Kontextkontrolle und deren Nullwert bei präfixunabhängigen Logits.
Diese Sätze betreffen die gemessenen Größen. Die Wirksamkeit einer
Auswahlstrategie bleibt eine Frage des Versuchs.

### Vergleich bei gleichem Anfragebudget

Die Tabelle zeigt die mittlere NLL in Nat je Zielzeichen nach 32
erfragten Zielen pro Modell. „Vorher“ ist der Stand nach dem
Aufwärmen. Der letzte Arm verarbeitet dieselben 32 Zufallsziele
dreimal. Die anderen Arme verarbeiten jedes ausgewählte Ziel einmal.

| Neuronen | Vorher | Zufall | U hoch | U niedrig | D | Wiederholung |
|---:|---:|---:|---:|---:|---:|---:|
| 128 | 3,84850 | 3,84664 | 3,84440 | 3,84803 | 3,84604 | 3,83582 |
| 512 | 3,84750 | 3,84173 | 3,84589 | 3,84185 | 3,84089 | 3,80885 |
| 2.048 | 3,84334 | 3,83080 | 3,83010 | 3,83072 | 3,83085 | 3,77762 |

Beide technischen Stufen bestanden. Bei 2.048 Neuronen änderte U die
Auswahl deutlich. Im Mittel stimmten 8,03 von 32 ausgewählten
Positionen mit der zufälligen Auswahl überein. Das ist nahe am
Erwartungswert von acht für zwei unabhängige Auswahlen.

**Die Prüfbedingung für 8.192 Neuronen wurde verfehlt.** U hoch
erreichte im Hauptversuch eine mittlere NLL-Differenz von −0,000705
gegenüber Zufall. Sechs von zehn Ziehungen verbesserten sich, eine
weniger als gefordert. Die Differenzen je Modellseed betrugen
−0,001929 für 113, +0,001332 für 157 und −0,001518 für 211.
Eine größere Stufe wurde deshalb nicht ausgeführt.

Der Messbereich war sehr eng. Vor dem Lernen lag U bei 2.048
Neuronen über alle Testfenster hinweg zwischen 0,978692 und 0,978717.
Das Maximum einer Gleichverteilung beträgt 0,978723. Das obere
Viertel nach U hatte im Mittel 3,84488 Nat Verlust, das untere
3,84205. In diesem Stadium unterscheidet der Rang nur schwach
zwischen leichten und schwierigen Beispielen.

Mit Wiederholung sank die NLL gegenüber Zufall um 0,053179 Nat.
Alle zehn Ziehungen und alle drei Modellseeds profitierten im Mittel.
Die Erstwahl verbesserte sich dabei nur um einen Treffer. Bei 3.840
Einzelvorhersagen erreichten Zufall 125, U hoch 113, U niedrig 134,
D 117 und Wiederholung 126 Treffer. D wurde über die Einzelmodelle
ausgewertet. Es gab keine gemeinsame Abstimmung zum Testzeitpunkt.

### Aufwand und Kontextkontrolle bei 2.048 Neuronen

Die Zeiten sind CPU-Wandzeiten für Auswahl und Training je Ziehung im
Kontrolllauf. Das Komitee benötigt alle drei Modelle für eine Entscheidung.
Die letzte Spalte summiert bei den Einzelverfahren die drei getrennten
Seed-Läufe. Vor dem Training war K im Mittel +0,000595 Nat.

| Verfahren | K nach Training | NLL bei vertauschten Zielen | Zeit für ein Modell | Zeit für drei Modelle |
|---|---:|---:|---:|---:|
| Zufall | +0,000581 | 3,83138 | 137 ms | 410 ms |
| U hoch | +0,000579 | 3,83068 | 462 ms | 1.386 ms |
| U niedrig | +0,000598 | 3,83132 | 459 ms | 1.377 ms |
| D | +0,000604 | 3,83146 | entfällt | 1.398 ms |
| Wiederholung | +0,000558 | 3,77818 | 415 ms | 1.244 ms |

Ein einzelnes Modell kann mit U nach 128 zusätzlichen
Präfixvorhersagen entscheiden. D verlangt 384 Vorhersagen. Die
mittlere Zeit sinkt entsprechend von 1.398 auf 462 ms. Für dieselben
drei Modellläufe zusammen sind die Kosten fast gleich. Ein einzelnes
Modell mit zufälliger Auswahl bleibt erheblich schneller.

Die Differenz zwischen Wiederholung und Zufall beträgt bei echten
Zielen −0,053179 Nat und bei vertauschten Zielen −0,053202 Nat.
Der Kontextvorteil liegt nach der Wiederholung um 0,000024 Nat
unter dem der Zufallskontrolle. Damit bleibt der Verlustgewinn auch
ohne die richtige Zuordnung zum Präfix erhalten. Das ist mit einer
besseren Anpassung an Zeichenhäufigkeiten vereinbar. Der Versuch
identifiziert die genaue Ursache des Gewinns nicht.

### Grenzen und Konsequenz

Das Verfahren nutzt die normierte Ausgabe eines einzelnen Modells
und die vorhandene Lernregel. Die Normalisierung und die Auswahl
über 32 Kandidaten passieren außerhalb der einzelnen Synapse.
Es gibt keinen Beleg dafür, dass eine Synapse diese Wahl allein
treffen kann. Das kurze Aufwärmen lässt die Ausgaben fast gleichverteilt.
Die drei Modellstarts und zehn Abschnitte aus denselben Büchern
begrenzen die Übertragbarkeit. Auch wenn die Textpositionen zwischen
Ziehungen getrennt sind, können kurze Textfolgen mehrfach auftreten.

**Entscheidung.** Das Einzelmodellverfahren bleibt experimentell.
Für den nächsten kleinen Versuch sollte die korrekte Zuordnung von
Präfix und Folgezeichen selbst das Erfolgskriterium sein. Dazu eignen
sich zwei gleich häufige Kontexte mit gleich häufigen Folgezeichen und
vertauschter Zuordnung als Gegenprobe. Dann liefert das Lernen bloßer
Zeichenhäufigkeiten keinen Vorteil. Eine Änderung am Standardtraining
oder ein VM-Lauf ist aus diesem Experiment nicht begründet.

## Reproduktion

Der Runner verwendet die in E-32 festgelegten Git-Stände
`265b7d1` von NERVA und `a2f09f2` von Nerva_Tokens in einem temporären
Verzeichnis. Die Eingaben liegen unter
`stuff/Messungen/token-text/gutenberg-scale`. Benötigt werden Python
mit dem Datenfilter von `tarfile`, Git und Cargo mit den lokal
gespeicherten Abhängigkeiten. Aus dem Projektverzeichnis ausführen
und für die Messung einen neuen Ausgabeordner angeben.

```bash
python3 -B NERVA_Math/research/experiments/run_intrinsic_uncertainty.py .nerva-runs/e33-repeat
python3 -B NERVA_Math/research/experiments/run_intrinsic_uncertainty.py --summarize .nerva-runs/e33-repeat
(cd NERVA_Math && lake build +Research.LocalDynamics)
```

Standardmäßig laufen bis zu drei Ziehungen gleichzeitig.
`tokens.tsv` enthält eine Zeile pro Größe, Ziehung, Arm und Seed.
Die Zeit und die Auswahl des Komitees wiederholen sich bei jedem Seed.
`summary.json` zählt sie pro Ziehung einmal und enthält die gepaarten
Differenzen sowie die Entscheidung über die größere Stufe. Die Prüfung
mit der zusätzlichen Kontextdiagnose reproduzierte in allen 240 Zeilen
die ursprünglichen Messwerte mit Ausnahme der Laufzeiten.
