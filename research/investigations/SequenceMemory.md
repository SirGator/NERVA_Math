# Satzweise gelernte Bindungen und Worterwerb

Die Datei [SequenceMemory.lean](../lean/Research/Model/SequenceMemory.lean)
beschreibt den schnellen Speicher des deutschen Lesers in
`NERVA_Modell/research/sequence_memory`. Der Leser erhält Sätze und
Fragen in Wortform. Seine trainierten Gewichte wählen Schreibadresse,
Quelle, Schreibstärke und Weiterleitung. Hier untersuchen wir, welche
Schlüsse unabhängig von der Qualität dieser Auswahl gelten.

## Massenbilanz

Eine Zeile der Matrix M besitzt nichtnegative Einträge mit Summe dᵢ ≤ 1.
Bei einem Zugriff mit x gelangt die Masse ∑ᵢ xᵢ dᵢ zu den gebundenen
Zielen. Beim Weiterleiten wird am bisherigen Ort i die Masse
xᵢ (1 − dᵢ) behalten. Damit verliert ein bereits erreichtes Endziel ohne
ausgehende Bindung sein Gewicht nicht. Das Lemma `follow_preserves`
zeigt, dass die gesamte Masse und Nichtnegativität erhalten bleiben.

Für eine normierte Quelle v mischt der Schreibvorgang v mit der
Weiterleitung von v. Jede Zeile erhält eine eigene konvexe Mischung
aus altem Inhalt und neuem Wert. `gated_write_valid` beweist, dass
die Zeilensummen weiterhin höchstens eins betragen. Der erste
Antwortzugriff darf dagegen Masse verlieren. Die zweite Weiterleitung
erhält genau die gefundene Masse. Den fehlenden Anteil füllt die
Verteilung des Ausgabemodells auf. `second_read_complete` ergibt
eine normierte nichtnegative Verteilung auf einem gemeinsamen,
gegebenenfalls mit Nullen erweiterten Adressraum.

## Wann die diskrete Schaltung anders entscheidet

Ein leeres Fach wird mit Stärke 3/5 auf A und danach mit Stärke 2/5
auf B geschrieben. Die resultierenden Gewichte sind 9/25 für A und
10/25 für B. Die Diskretisierung an der Schwelle 1/2 erzeugt beim
ersten Schritt A und überspringt den zweiten. Die Reihenfolge zwischen
A und B kehrt sich um, siehe `threshold_reversal`. Das ist ein
Gegenbeispiel zur allgemeinen Übertragbarkeit der Wahl zwischen diesen
beiden Zielen. Die Messung muss beide Ausführungsarten separat prüfen.

## Ergänzte Wörter und unveränderte Antworten

`lexical_retention` behandelt eine feste, deterministische
Antwortfunktion einschließlich der Stoppregel. Eine Erweiterung der
Eingangsvektoren lässt ihre Ausgabe auf jedem Wortstrom ohne
erweitertes Wort unverändert, sofern die Kopieradressen, die
Wortzerlegung und alle übrigen Parameter gleich bleiben. Der Satz
gilt auch für unbekannte Eigennamen außerhalb der Erweiterung.
Eine alte Geschichte mit einem heute neu belegten Wort liegt außerhalb
der Bedingung.

`indistinguishable_roles` zeigt eine Grenze des ursprünglichen Lesers.
Stimmen die Eingabemerkmale zweier Verben und ihre lokalen Adressen
überein und ist der übrige kodierte Wortstrom gleich, kann dieselbe
deterministische Funktion keine zwei verschiedenen Sollfolgen von
Ausgabeadressen erzeugen. Das gilt etwa dann, wenn ein Verb einmal
vorkommt und die Antwort zwischen zwei schon genannten Orten wählen
muss. Wenn der Zieltext nur das ersetzte Wort selbst kopieren soll,
können identische Adressfolgen verschiedene Texte darstellen.

Die algebraischen Sätze rechnen über endlichen Mengen und rationalen
Zahlen. Es gibt hier keinen Beweis für Rundungsfehlergrenzen, die
Korrektheit der Rust- oder Tensorprogramme, den Lernerfolg oder
die inhaltliche Richtigkeit einer Antwort. Dazu dienen separat
die Messungen und die Kontrolle der Abrufspuren.

## Der Name aus einem früheren Satz

Ein zusätzlicher Verweis speichert eine Mischung früherer Wortadressen.
Sei z seine Verteilung mit Gesamtmasse d ≤ 1 und h die normierte
Wortwahl im aktuellen Satz. Der Leser bildet für Schlüssel und Quelle
jeweils p z + (1 − p d) h. Das Tor p nimmt Werte zwischen null und
eins an. `refer_valid` beweist die Normierung auch beim ersten Satz,
wenn der frühere Verweis leer ist. `save_valid` beweist, dass die
Aktualisierung des Verweises seine Massengrenze bewahrt.

`absent_key_unchanged` behandelt eine Folge diskreter Ersetzungen.
Wenn ein Name in keiner der gewählten Schreibadressen vorkommt, kann
seine direkte Zuordnung nicht geändert werden. Dies schränkt den
ersten Leser ein, dessen Schlüssel immer im aktuellen Satz steht.
Der neue Leser kann den früheren Namen aufnehmen. Dann garantiert
`reference_changes_only_key` bei einer einzelnen Ersetzung den
neuen Inhalt und unveränderte direkte Inhalte aller anderen Adressen.
Ein zweiter Zugriff kann sich trotzdem ändern, etwa bei der Kette
Gegenstand → Person → Ort. Auch kann der gelernte Leser eine falsche
Person wählen. Die Auswertung prüft den vollständigen Antworttext
zusätzlich zum Verlauf der Adressen.
