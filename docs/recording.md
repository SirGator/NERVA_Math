# Welche Schritte eines gemeinsamen GPU-Laufs dürfen lernen?

[Die Sätze](../src/NERVA/Runtime/Recording.lean) gelten pro
unabhängiger Aufnahme. Die Dynamik \(z_{t+1}=F(z_t,x_t)\) darf
rekurrent sein und synaptische Spuren, Freisetzungszeitpunkte und
Rückkopplung in ihrem Zustand enthalten. Während der Aufnahme gelten
feste Parameter. Ein späterer Schritt kann frühere Schritte nicht
rückwirkend im Vorwärtslauf ändern.

## Lokale Beobachtungen

`valid_rows` zeigt, dass die ersten \(n\) aufeinanderfolgenden
Zustandspaare bei jedem angehängten Text gleich bleiben.
`same_formation` wendet diese Aussage auf das bestehende Fenster
für die [Bildung neuer Synapsen](../src/NERVA/Development/ActivityFormation.lean)
an. Auch vorher gesammelte Evidenz darf vorhanden sein.
`same_evidence` bewahrt die Summe und den Nenner für lokale
Gewichtsänderungen. Damit kann man die realen Beiträge mehrerer
Beispiele in der ursprünglichen Reihenfolge zusammenführen.

Unbenutzte Schritte weiterhin lokal auszuwerten wäre fehlerhaft.
Im Beispiel `spurious_oja` liefern ein Quellsignal null, Zielaktivität
½, Betrag ½ und Übertragungsfaktor ½ einen Oja-Beitrag von −1/16.

## Fehlerweitergabe über die Zeit

`same_reverse` erlaubt einen gemeinsamen Rückwärtszustand für
Zellzustände, Synapsenspuren und trainierbare Parameter. Der lokale
Rückwärtsschritt muss bei zwei verschwindenden Argumenten null
liefern. Wenn der angehängte Abschnitt nur Nullbeiträge aus der
Ausgabe erhält und der terminale Rückwärtszustand null ist, bleibt
der gesamte frühere Rückwärtslauf unverändert. Kontraktion der
Vorwärtsdynamik ist dafür keine Voraussetzung.

`masked_prompt` zeigt den Unterschied zu unbewerteten Schritten
vor dem Ziel. Ein späterer Beitrag eins und zweimalige Halbierung
ergeben trotz lokaler Null am ersten Zeitpunkt einen Rückfluss von ¼.

## Geltungsbereich

Im [Framework](https://github.com/SirGator/NERVA/commit/6dfdff7)
zählen für die lokale Regel gültige Perioden, für die Strukturbildung
gültige Taktübergänge. [Token](https://github.com/SirGator/Nerva-Token/commit/5c5e01a)
setzt die zusätzlichen Ausgangsableitungen auf null. Die unabhängigen
Beispiele teilen während des Vorwärtslaufs keine Zustände.
Der Beweis erlaubt keine Fortsetzung aus einem künstlich verlängerten
Endzustand und deckt keine unterschiedlichen Rundungsfolgen
auf paralleler Hardware ab.

~~~sh
lake env lean -DwarningAsError=true src/NERVA/Runtime/Recording.lean
lake build NERVA Token
~~~
