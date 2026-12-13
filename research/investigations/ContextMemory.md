# Auswahl einer Antwort durch mehrere mögliche Textstellen

Die [Lean-Prüfung](../lean/Research/Model/ContextMemory.lean)
behandelt die Positionsmengen vorgeschlagener Antworten. Sie
verwendet deren Überschneidung im Text. Zwei identische Wörter an
verschiedenen Positionen unterstützen einander damit nicht. Der
spätere Wortvergleich mit den Referenzantworten ist eine andere
Messung.

## Entscheidung

Für zwei nichtleere Mengen A und B von Wortpositionen ist der
Dice-Koeffizient D(A,B) = 2 |A ∩ B| / (|A| + |B|). Der erwartete
Nutzen eines Kandidaten A beträgt die Summe der D(A,B) mit den
jeweiligen Gewichten der Vorschläge B. Jeder Beitrag liegt zwischen
null und dem Gewicht seiner Stimme. Die Wahl nach erwartetem Nutzen
ist verwandt mit [Minimum-Bayes-Risiko-Dekodierung](https://aclanthology.org/2022.tacl-1.47/).
Die Gewichte stammen aus der Schaltung. Sie müssen keine wahren
Wahrscheinlichkeiten sein.

Zwei gleich gewichtete Vorschläge für die Wörter 0 bis 2 und 2
bis 4 erzielen beide 2/3. Das längere Intervall 0 bis 4 erzielt
3/4. Wenn der erste Vorschlag dreimal so schwer wie der zweite
wiegt, ist wiederum der erste besser. Damit gibt es einen
nachgewiesenen Grund, neue Kombinationen von Anfang und Ende
zuzulassen und sie einzeln zu bewerten.

## Fehler der endlichen Darstellung

Die Schaltung verteilt 8 192 ganzzahlige Stimmen auf bis zu 64
Einzelvorschläge. Zuerst wird je Leser die berechnete Masse
abgerundet. Die übrigen Einheiten gehen an die größten Reste.
Voraussetzung für die folgenden Sätze sind gleiche Gesamtmasse eins
und ein Fehler von höchstens 1/8192 je Vorschlag. Die Ähnlichkeit
wird nach unten auf Schritte von 1/2048 gerundet.

Weil die Gesamtmasse gleich bleibt, kann sich der gewichtete Nutzen
einer festgehaltenen Antwort durch die Gewichtsänderung um höchstens
die Hälfte der Anzahl der Vorschläge mal dem einzelnen Fehler ändern.
Der Beweis zentriert jede Ähnlichkeit durch Verdoppeln und Abziehen
von eins. Beim Vergleich zweier Kandidaten kommt ein einzelner
Abrundungsschritt hinzu, da sich beide Ähnlichkeiten nur nach unten
ändern. Die Sätze `regret` und `circuit_budget` ergeben zusammen

    möglicher Nutzenverlust ≤ 64/8192 + 1/2048 = 17/2048.

Der Wert liegt unter 0,00831. Hat ein Kandidat vor der Rundung
einen größeren Vorsprung als diese Grenze gegenüber jedem anderen
Kandidaten, bleibt er Sieger. Das gilt bei **gleicher Auswahlmenge**.
Die native Umsetzung vergleicht jedes gemessene Potenzial mit der
exakten ganzzahligen Summe in Einheiten von 2⁻²⁴. Die Lean-Aussage
formalisiert die rationalen Ungleichungen. Die Erzeugung der
Gewichte aus Gleitkommawerten, die Eigenschaften des Sprachencoders
und die Richtigkeit des Zitats sind außerhalb des Beweises.

## Vorauswahl und Grenzen

Die lokale Rangfolge offener Textanfänge bleibt bei einem gemeinsamen
positiven affinen Schritt für strikt getrennte Werte erhalten. Die
frühere [Analyse der Stromfolge](PassageMemory.md) behandelt die
Fortsetzung und den Sonderfall eines einzigen Wortes. Hier bleibt
die Zahl der stärkeren Öffnungen erhalten. Gleichstände durch
Rundung bedürfen einer eigenen Kontrolle.

Eine andere Frage ist die Weglassung von Vorschlägen jenseits der
stärksten 32 je Leser. Sind t die weggelassene Masse und g der
Vorsprung nach erneuter Normierung, genügt (1 − t) g > t, um die
Rangfolge zweier fester Antworten zu sichern. Bereits bei t = 1/10
und g = 1/10 kann der Rest den Ausgang ändern. Auch ein weiterer
Kandidat mit bisher unbekannten Grenzen ist möglich. Der Beweis
liefert daher keine Garantie für das Optimum über sämtliche
denkbaren Antworten.
