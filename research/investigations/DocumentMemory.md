# Wann reicht die bisher gelesene Quelle?

Zu einer Frage liefert eine erste Suche eine Liste von Absätzen.
Ein aufwendigerer Leser bestimmt für jeden geöffneten Absatz eine
Antwortstelle. Eine Schaltung prüft anhand von Textmerkmalen und
Lesesignalen, wie gut der Absatz zur Frage passt. Wir wollen mit
wenigen Lesevorgängen dieselbe Entscheidung erreichen wie bei
vollständigem Lesen und den Geltungsbereich der Garantie angeben.

## Modell

In [DocumentMemory.lean](../lean/Research/Model/DocumentMemory.lean)
hat jeder Kandidat eine Adresse, einen ganzzahligen Suchwert U und
einen natürlichen Abzug P. Sein Endwert ist S = U − P. Der erste
gelesene Absatz liefert den Startzustand. Weitere Kandidaten stehen
nach fallendem U geordnet bereit. Nur ein strikt höheres S verdrängt
den bisherigen Sieger. Die Endwerte dürfen negativ werden.

Die Umsetzung in NERVA_Modell unter research/document_memory
verwendet vier Ranglisten und einen Abzug zwischen 0 und 4 096.
Die Modellannahme betrifft das Ergebnis der Umrechnung in eine
ganze Zahl. Der Beweis setzt deterministische Bewertungen pro Frage
und Text voraus. Er lässt die Entstehung der Textvektoren, Potenziale
und Rundungen offen.

## Der sichere Schluss

Sei B der Endwert des bisher besten Absatzes, U der Suchwert des
nächsten Absatzes. Für jeden ungelesenen Absatz gilt S ≤ U.
Aus U ≤ B folgen dieselbe Adresse und derselbe Endwert wie bei
vollständiger Suche. Der Vorrang der früheren Adresse bei gleichem
Endwert ist hier entscheidend. Der Satz `selective_exact` zeigt
die Gleichheit des gesamten gewählten Datensatzes für beliebige
endliche sortierte Listen. Mit `after_prefix` genügt zum Fortsetzen
der bisherige Sieger.

Ist umgekehrt U > B, reicht der bloße Hinweis auf nichtnegative
Abzüge für einen Abbruch nicht aus. Ein möglicher nächster Absatz
mit Abzug null verbessert den Sieger streng. Das zeigt `sharp`.
Eine genauere Schranke könnte weitere Eigenschaften des Prüfers
ausnutzen.

## Abbruch trotz Restunsicherheit

Mit `residual` ist der Abstand vom besten erreichbaren Endwert
bei einem erzwungenen Stopp höchstens max(0, U − B).
`cap_can_fail` konstruiert für jede feste zusätzliche Lesezahl k
ein Gegenbeispiel. Der Start und k weitere Absätze erhalten jeweils
Suchwert 1 und Abzug 2. Der folgende Absatz hat Suchwert und
Abzug 0. Sein Endwert 0 schlägt −1 trotz schlechterer Suchposition.
Alle Adressen sind verschieden konstruiert.

Für die Übertragung auf reale Texte prüfen wir getrennt, ob der
selektive Ablauf wirklich dieselben gelesenen Werte wie die
Kontrollrechnung erzeugt, wie oft die Schranke erreicht wird und
wie häufig das Zitat mit der Referenzantwort übereinstimmt. Die
mathematische Garantie gilt für die interne Entscheidung. Sie
liefert keine Sicherheit über die sachliche Richtigkeit einer Antwort
und auch keine Schranke für den möglichen Verlust an Wort-F1.

## Eine einzelne Quelle vor der Antwortwahl prüfen

Im Zusatzversuch kennen wir einen Teil des Potenzialunterschieds
bereits aus Wortmerkmalen. Zu jeder unbekannten Größe schalten
drei aufsteigend geordnete Schwellen. Mit Beiträgen a, b und c
sind nur 0, a, a + b oder a + b + c möglich. Der größte dieser
vier Werte ist auch für negative Gewichte eine Obergrenze.
`drive_bound` addiert die Einzelgrenzen, die bekannten Beiträge
und einen einseitigen Fehlerspielraum. Bei gemeinsamem Nenner D
gilt für den skalierten ganzzahligen Antrieb v der Abzug
⌊λ · (D − max(−D, min(D, v))) / (2D)⌋.
`deduction_antitone` überträgt die Schranke auf den Abzug.

Mit `omit_one` darf die weitere Suche eine einzelne Quelle
weglassen, falls bereits ihr günstigster Endwert den bisherigen
Sieger nicht übertrifft. Die späteren Suchwerte brauchen dafür
keine Ordnung. In der Praxis muss man die bekannten Beiträge,
die Abweichung des nativen Lesers und die Wirkung der Rundung
gesondert prüfen. Die Beweise modellieren diese Abweichung als
Voraussetzung. Sie verifizieren keine Gleitkommaimplementierung.

## Bezug zur Literatur

Die Verwendung von Obergrenzen bei der Suche knüpft an
[Broder et al. (2003)](https://doi.org/10.1145/956863.956944) an.
Hier bezieht sich die Schranke auf die nachträgliche Auswahl unter
bereits sortierten Absätzen. Die vorgelagerte Rangbildung über die
gesamte Sammlung bleibt erforderlich.
