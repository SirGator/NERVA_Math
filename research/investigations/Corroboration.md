# Berichtigung durch zusätzliche Beobachtungen

[Geprüftes Modell](../lean/Research/Model/Corroboration.lean) ·
[Zielkarte](../GOALS.md) · KM-610 bis KM-629

## Welche Information fehlt?

Bei zwei Welten mit entgegengesetzten Zielbits sieht eine feste
Auswertung pro Fall i zunächst dieselbe Erfahrung. Ein zusätzlicher
Beobachter kann zwei verschiedene Meldungen xᵢ und zᵢ erzeugen.
Bei n Paaren und d verschiedenen Meldungspaaren gilt

```text
Treffer in beiden Welten zusammen ≤ n + d.
```

Der Satz `information_budget` erlaubt sogar eine vom Fall i
abhängige Auswertung. `table_tight` gibt den passenden Leser bei
Kenntnis der Tabelle an. Die Aussage erfasst auch Codes mit einer
unveränderten Sondermeldung für keine Beobachtung. Eine Abfrage
kann bezahlt werden, ohne d zu erhöhen. G1 und G9 trennen damit
die Verfügbarkeit von Information vom Vermögen, sie zu lernen.

## Wann hilft ein weiterer Beobachter?

Bei zwei gleich wahrscheinlichen Zielwerten und bedingt unabhängigen,
symmetrischen Fehlern stehen für die vier möglichen Ausgabepaare
je zwei Wahrscheinlichkeiten in `pairScore`. Der gemeinsame Faktor
1/2 der beiden Welten ist ausmultipliziert. Für 1/2 ≤ q ≤ p ≤ 1
liegt die erwartete Erfolgsrate bei höchstens p. Der erste Kanal
erreicht die Grenze. Daraus folgt keine entsprechende Grenze bei
ungleichen Ausgangswahrscheinlichkeiten oder abhängigen Fehlern.

Bei drei Stimmen liefert `consult_majority` exakt die Mehrheit.
Die dritte Meldung ist nur bei Widerspruch nötig. Die Kostenformel
`requests` setzt die genannte Unabhängigkeit voraus.
Bei unabhängigen Richtigkeitsereignissen erhöht die dritte Stimme
die Trefferzahl gegenüber der ersten im Erwartungswert genau dann,
wenn (1−p)qr > p(1−q)(1−r). Für reale Urteile ohne garantierte
Unabhängigkeit vergleicht `net_batch` gewonnene und verlorene
Treffer auf derselben endlichen Menge. `revisions_bounded` begrenzt
beide Arten von Änderungen gemeinsam. Die ersten beiden Stimmen
müssen die dritte nicht kennen. Zur Gleichheitsprüfung im Versuch
kann diese nachträglich aus derselben archivierten Tabelle
ermittelt werden.

## Änderbarkeit und Symmetrie

Mit a lokalen positiven und b lokalen negativen Vorschlägen ist
die Stärke (a+1)/(a+b+2). Bei festem Zählerstand bestimmen
`positive_step` und `inertia` Zuwachs und Verzögerung bis zum
Führungswechsel. Für `third_switch` betrachtet die Struktur
`Trace` die vorgeschlagene Richtung als positiv. Eine
vorangegangene Serie der Gegenrichtung entspricht der Länge null.
Drei gleiche neue Vorschläge reichen bei der angegebenen
Rücksetzung, selbst bei beliebigem anfänglichem Rückstand.
Auch drei falsche Impulse können die Richtung ändern.

Wenn Eingang und bestätigte Wirkung zusätzlich invertiert
dargeboten werden, folgen für die reine Zählregel komplementäre
Stärken. `asymmetry_cost` liefert eine Häufigkeitstabelle, bei
der eine vorher bevorzugte Zuordnung verloren geht.
Künstliche Wiederholungen sind zusätzliche Impulse und keine
unabhängigen Daten.

## Kann die erste Stufe allein alle neuen Fälle lernen?

Bei zwei Zeilen und zwei Spalten sollen die beiden Diagonaleinträge
Ja und die übrigen Nein ergeben. Die vier Differenzen der Potenziale
seien a, b, c und d in Zeilenfolge. Vier Treffer mit Mindestmarge t
verlangen a − b − c + d ≥ 4t. Eine reine Summe aus einem Beitrag
je Zeile und einem je Spalte hat auf der linken Seite den Wert null.
Damit fehlt mindestens ein Treffer bei jeder positiven Schwelle.
Die schwächere Voraussetzung in `four_margin` lässt einen messbaren
Rundungsrest zu.

Bei getrennten Vierergruppen ergibt `rectangle_budget` mindestens
einen Fehler je Gruppe ohne Zusatzbeitrag unter der angegebenen
Kontrastbedingung. Bei den übrigen Gruppen ist das nur die triviale
Grenze von vier Treffern. `one_override` zeigt an einem expliziten
Beispiel, dass eine eigene Antwort an einer Ecke genügen kann.
Es ist keine Aussage darüber, wie diese Antwort gelernt wird.

## Reichweite

G13, G18 und G19 betreffen Komponenten der Entscheidung. Aus dem
Auftreten eines Rückfrageimpulses folgt weder allgemeine
Metakognition noch die Erfüllung aller Anforderungen von G19.
Die Zählerrechnung verwendet rationale Zahlen. Die Softwareprüfung
muss Zeitfenster, Übertragungsreihenfolge und Rundung separat
nachweisen. Die Experimentreihe steht in
`NERVA_Modell/research/corroboration`.
