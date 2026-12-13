# Helligkeit, Zeichentakte und gerundete Projektion

Die [Lean-Datei](../lean/Research/Model/VisualReader.lean) trennt
drei Stufen des visuellen Lesers in
`NERVA_Modell/research/visual_reader`. Die Eingabebilder werden
zur Auswertung in einzelne Textzeilen zerlegt. Der Nachweis
beginnt bei den daraus gewonnenen Dunkelwerten. Die Aussagen
über die Zeichenklassen setzen die verborgenen Merkmale als
gegeben voraus.

## Was die Impulse erhalten

Eine Zeile wird spaltenweise abgetastet. Je Ortskanal liegen
acht Schwellen bei 16, 48, 80 bis 240. Für eine Schwelle wird
bei Eintritt in den dunkleren Bereich ein positiver, beim
Austritt ein negativer Impuls gezählt. Die Implementierung
verwendet getrennte Zellen und subtrahiert die zweite Zahl.

`net_count` beweist die Differenz der erreichten Stufen für
einen Wechsel. `integration` zeigt durch Induktion über die
Spaltenfolge, dass bei bekanntem Anfangsstand die Integration
aller Änderungen genügt. Für Bytewerte liefert `raster`
genau die abgerundete Division von x + 16 durch 32. Dieser
Stand ist verlustbehaftet. Die Werte 16 und 47 lösen aus
demselben Vorzustand dieselbe Bilanz aus. Der maximale
Fehler der Rekonstruktion aus 32 mal dem Stand ist 16.
Das erfasst die Abtastung, nicht das vorgeschaltete
Zuschneiden, die Größenänderung oder den Kontrast.

## Welches Gedächtnis ein Fensterausschnitt braucht

Wenn der Zeilenanfang außerhalb des Fensters liegt, fehlt dem
Leser unter Umständen der vorherige Stand. Für eine beliebige
Fensterlänge und eine einzelne der 24 Bildzeilen zeigt
`window_bound`, dass jeder ganzzahlige Schätzer aus Änderungen
allein im schlechtesten Fall mindestens vier Stufen danebenliegt.
Denn auf konstantem Weiß und Schwarz sind alle Änderungen gleich
null, die gesuchten Stufen aber null und acht. Die konstante
Ausgabe vier erreicht diese Fehlerschranke auf allen Eingaben.

`recover` rekonstruiert die Endstufe, wenn die Anfangsstufe
gegeben ist. `state_bound` zeigt auch die Notwendigkeit von neun
unterscheidbaren Speicherzuständen für exakte Rekonstruktion.
Die konstanten Verläufe mit Dunkelwerten 31 mal i für i von null
bis acht liefern neun verschiedene Stufen bei genau demselben
Änderungsfenster. Jede Zusammenlegung zweier Anfangszustände
müsste bei mindestens einem dieser Verläufe scheitern.

Der Seitenleser stellt seinem Faltungsnetz die fortlaufende
Summe und die Änderung gemeinsam bereit. In der Auswertung
erfasst ein Ausgabetakt höchstens 51 Eingabespalten aus den
Faltungen mit Breite neun und sieben weiteren Schichten mit
Breite drei bei Schrittweite drei nach der ersten Faltung.
Das motiviert den getrennten Versuch mit jeweils einem Signal.
Die Beweise betreffen die Rekonstruktion der Stufe. Die richtige
Zeichenwahl kann schon mit weniger Information gelingen.

## Wie viele Takte eine Abschrift braucht

Ein Ausgabepfad besteht aus Zeichenklassen und einer
zusätzlichen leeren Klasse. Letztere ist vom druckbaren
Leerzeichen verschieden. Die Regel `decode` unterdrückt
direkt aufeinanderfolgende Wiederholungen und gibt die
leere Klasse nicht aus. Daher braucht etwa der Text SEE vier
Takte. Zwischen den beiden E muss eine leere Klasse stehen.

`lower` gilt für jeden Pfad und beliebige Vorgängerklassen.
`encode` konstruiert umgekehrt einen Pfad durch gezieltes
Einfügen von Leertakten. `round_trip` erlaubt beliebig
viele abschließende Leertakte. Die Äquivalenz `feasible`
verbindet beides. Bei drei Eingabespalten pro Ausgabetakt
liefert `width` eine exakt prüfbare Bedingung für die
Breite einschließlich Rand. Gezeigt ist die Existenz eines
Pfades. Die Wahrscheinlichkeit dieses Pfades muss gelernt
werden.

## Welche Entscheidungsabstände ausreichen

Für jeden Ausgang sind die ungerundeten Eingänge u und Gewichte v
bereits mit 512 beziehungsweise 4096 skaliert. Der Versatz wird
mit dem Produkt beider Faktoren skaliert. x und w seien die
gerundeten Werte. Unter der Voraussetzung eines maximalen
Rundungsfehlers von einem halben Schritt folgt aus
`product_error` die Abschätzung

```text
4 |u v − x w| ≤ 2 |x| + 2 |w| + 1
```

Der vierfache Fehler eines ganzen Ausgangs ist gemäß
`projection_error` durch die Summe dieser Ausdrücke plus zwei
für den Versatz beschränkt. Sei C der so berechnete Vektor
und S der gerundete Klassenwert. Der Sieger k bleibt gemäß
`stable` eindeutig, sofern für alle j ungleich k gilt

```text
4 (S[k] − S[j]) > C[k] + C[j].
```

Die Messprüfung kontrolliert die Rundungsannahmen und verwirft
Zustände, die ein Abschneiden verlangen würden. Die Aussage
betrifft die exakt gerechnete Projektion der gegebenen Werte.
Die tatsächliche Gleitkommareduktion kann weitere Abweichungen
einführen. Sie wird separat mit der ganzzahligen Wahl verglichen.
Eine einzelne stabile Klasse beweist noch keinen stabilen
Zeichenimpuls. Dessen Unterdrückung hängt auch von der
unmittelbaren Vorgängerklasse ab.

`no_overflow` liefert eine hinreichende Schranke für den Betrag
des ganzzahligen Skalarprodukts mit Versatz. Die Implementierung
prüft die Gewichtsmasse vor der ersten Verarbeitung. Die
Absolutbeträge begrenzen auch jede Teilsumme. Der Beweis
betrifft dieses Rechenmodell. Er deckt keine Parser, fremden
Bildformate, Lernprozesse oder die fachliche Richtigkeit
nachfolgender Antworten ab.
