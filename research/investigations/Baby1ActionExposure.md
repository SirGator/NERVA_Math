# Baby-1 · Was ein eigener Handlungsverlauf abdeckt

Im bisherigen Debian-Live-Erwerb waren die Lernhandlungen physisch
kontrolliert vorgegeben. Geprüft wurde danach, ob der fortgesetzte native
Zustand eine passende Handlung zu einem visuellen Ziel auswählen konnte.
Wenn das Netzwerk während des Erwerbs seine Handlungen selbst erzeugt,
wird die Verteilung der tatsächlich ausgeführten Handlungen zu einem
Teil des Versuchsergebnisses.
[Live-Erwerb und kontrollierte Handlungsfolge](https://github.com/SirGator/NERVA_Modell/blob/040d94b8824fb952153fd7a713d3ce65a904162d/research/action_effect/debian_goal_choice/online/README.md)

## Identifizierbarkeit entlang der ausgeführten Handlungen

Das Modell betrachtet eine endliche Beobachtungsphase und eine feste
deterministische Zuordnung von Handlungen zu Wirkungen. Die nächste
Handlung darf von allen bisherigen Beobachtungen abhängen, die im
internen Zustand enthalten sind. Wird eine verfügbare Handlung nie
ausgeführt, lässt sich ihre Wirkung austauschen, ohne die Zuordnung
an anderen Handlungen oder den gesamten beobachteten Zustandsverlauf
zu verändern. Die beiden vereinbaren Modelle widersprechen sich allein
bei dieser Handlung. Die Modellklasse muss eine solche Änderung am
einzelnen Eintrag zulassen.
`Research.ActionChoice.Exposure.unvisited_countermodel` konstruiert
das alternative Wirkungsmodell und verwendet den vorhandenen Beweis
zur Gleichheit beobachteter Verläufe.
[Basismodell des geschlossenen Verlaufs](../lean/Research/ActionChoice/History.lean)

Umgekehrt müssen zwei deterministische Modelle, die dieselben tatsächlich
ausgeführten Handlungen und Wirkungen erklären, bei jeder im Protokoll
vorkommenden Handlung übereinstimmen. Deckt das Protokoll alle
verfügbaren Handlungen im selben Kontext ab, stimmen beide Modelle auf
diesem gesamten Bereich überein.
`Research.ActionChoice.Exposure.visited_agreement_iff` formalisiert
diesen Zusammenhang. Die Modelltests prüfen drei mögliche Handlungen
mit einer Wahl, die von der vorigen Beobachtung abhängt, und getrennt
ein vollständig abgedecktes Protokoll.
[Lean-Sätze](../lean/Research/ActionChoice/Exposure.lean) ·
[Modelltests](../validation/CheckActionExposure.lean)

## Messbezug für den Erwerb mit eigenen Handlungen

Für die Auswertung zählt die quittierte Ausführung im Debian-Gast mit
zugehörigem Vorher- und Nachherbild. Kandidaten der Motorik, fehlende
Bestätigungen und bestätigte Handlungen mit unverändertem Bild sind
verschiedene Beobachtungen. Eine stille Lernphase liefert Beispiele für
Warten, wenn Warten als eigener Verlauf erfasst wurde. Für die Wirkung
einer Taste liefert sie keine direkte Probe. Je Netzstart und
vergleichbarer Ausgangslage lassen sich deshalb die Zahl verfügbarer,
ausgeführter und auswertbarer Alternativen getrennt berichten. Ein
fehlender Erwerb bei fehlender Exposition hat eine andere empirische
Aussage als ein fehlender Erwerb nach tatsächlich ausgeführter Alternative.

Die Eindeutigkeit im Modell setzt einen identischen wirkungsrelevanten
Kontext voraus. Dasselbe sichtbare Vorbild kann bei unterschiedlichem
verdecktem Zustand verschiedene Folgen haben. Abdeckung über mehrere
Ausgangslagen hinweg reicht nur, wenn der beanspruchte Bereich diese
Unterschiede berücksichtigt. Das vollständige Protokoll prüft die
Informationsgrundlage des Erwerbs. Eine gelernte Wirkung und die spätere
Auswahl eines neuen Ziels brauchen eigene Messungen.

```bash
lake build Research.ActionChoice
lake env lean -DwarningAsError=true research/validation/CheckActionExposure.lean
```
