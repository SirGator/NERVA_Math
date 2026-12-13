# Was kann mehr Kapazität an einem Fehler ändern?

[Lean-Modul](../lean/Research/Model/CapabilityLab.lean) ·
Versuch `NERVA_Modell/research/capability_lab`

## Informationsgrenze

Aus E(x₁) = E(x₂) folgt F(E(x₁)) = F(E(x₂)).
Das ergänzt die vorhandenen Resultate aus
[FastMemory](../lean/Research/Model/FastMemory.lean) und
[GuiNavigation](../lean/Research/Model/GuiNavigation.lean).
`same_history` umfasst komplette endliche Eingabefolgen.
Der Anfangszustand einschließlich synaptischer Gewichte muss
derselbe sein, ebenso die Übergangsfunktion. Auch Ereigniszeiten
oder interne Zufallsbits müssen übereinstimmen, sofern sie Teil
der Eingabe oder des Zustands sind. Aktive Beobachtung kann die
Voraussetzungen ändern, wenn sie neue Information beschafft.

`factorization` gibt die Umkehrung für eine unbeschränkte Klasse von
Lesern an. Bei nichtleerer Zielmenge existiert ein passender Leser
genau dann, wenn alle Reize mit gleichem Code dasselbe Ziel haben.
Der Existenzbeweis wählt für jeden erreichbaren Code einen
Repräsentanten. Die Rechenzeit, die Anzahl von Zellen und eine
Lernregel sind damit offen.

## Zwei überprüfbare Grenzen für einen eingefrorenen Leser

* Bei paarweise gleichen Eingängen mit jeweils entgegengesetzten
  binären Sollantworten hat jede feste binäre Ausgabe genau einen
  Treffer pro Paar (`paired_total`). Eine Verweigerung zählt in
  diesem Modell nicht als dritte Klasse.
* Es gibt daneben Fehler trotz unterscheidbarer Eingänge. Seien
  L und R beliebige Funktionen und sei der Abstand der
  Ausgangspotenziale L(x) + R(y). Auf jedem Rechteck ist die
  Summe der beiden Diagonalen gleich. Bei positivem Abstand gewinnt
  Ausgang eins, sonst null. Ein Schachbrett mit zwei diagonal
  positiven Feldern erfordert eine positive und eine nichtpositive
  Diagonalsumme. Das ist unmöglich. `additive_bound` liefert
  höchstens drei Treffer, `tight` zeigt drei erreichbare Treffer.

Die Aussage gilt für die Summe beliebig vieler getrennter Beiträge
bei exakter Addition. Die Messung rekonstruiert diese Summe aus
den gelernten Kontakten und prüft daneben die Spannungen in der
Ereignissimulation. Rundungen an der Entscheidungsgrenze werden
gesondert gezählt. In der gemeinsamen Verarbeitung kann bereits
eine Zelle durch das Zusammenfallen beider Reize reagieren.
`lookup` zeigt die Darstellbarkeit aller vier Zielwerte bei
eigener Adresse pro Kombination. Eine vorgegebene Adresse für jedes
Paar beantwortet die Frage nach autonomer Begriffsbildung nicht.
