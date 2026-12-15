# LR-0085 · Gemeinsame Prüfung von NDM-0

[Bericht](../investigations/LR-0085.md) · [Lean-Import](../lean/Research/Integrated.lean) · [14 Beispiele](CheckIntegrated.lean) · [Wissenskarte](../KNOWLEDGE_MAP.md) KM-1615 bis KM-1632

Die 18 Sätze betreffen deterministische Fortsetzung, ein vereinfachtes
Zeitfenster und die Verknüpfung externer Beobachtungen. Die fünf
Prüfmengen sind als Parameter frei. Die Mathematik legt keine
Sehschwelle, Explorationsquote oder erforderliche Aktivitätsrate fest.
Die Mengen, Testergebnisse und Paarvergleiche dürfen keinen Pfad in
die lokalen Lernregeln besitzen.

## Fortgesetzter Zustand und Uhren

[Continuity](../lean/Research/Integrated/Continuity.lean) bildet die
gesamte Sitzung als deterministische Folge ab. Ein Schrittreiz kann
den Wert für keine äußere Eingabe annehmen. Bei einem lebenden
Regelkreis gehören Sensor, Aktor, Umwelt und ihre Zufallszustände in
den Zustand oder in eine vollständig aufgezeichnete Eingabefolge.
Für die Wiedergabe einer festen Folge belegen gleiche Präfixe noch
keine Gleichheit der nach einem Eingriff selbst gewählten Folge.

| Satz | Annahmen und Schluss | Prüffrage und Grenze |
|---|---|---|
| `resume` | Nach n Schritten wird der vollständige Zustand für weitere m Schritte mit dem Rest der Folge verwendet. Der Endzustand stimmt mit n+m Schritten überein. | Beim Speichern auch Verzögerungen, aktive Spuren und die Umwelt erfassen. Eine unvollständige Serialisierung erfüllt die Voraussetzung im Allgemeinen nicht. |
| `same_history` | Identischer Übergang, Start und Eingaben auf [0,n) ergeben denselben Zustand bei n. | Gleiche Seeds reichen bei verschiedenem äußeren Verlauf nicht aus. |
| `cover` | Eine Prüfung jedes Intervalls bis n+m ist gleichwertig mit den Prüfungen bis n und in den nächsten m Intervallen. | Ein positiver Befund am Ende lässt Ausfälle zwischen Stichproben offen. |
| `any_finite_run` | Für beliebiges n kann das erste Versagen im Intervall mit Index n liegen. | Ohne weitere dynamische Invariante folgt aus 24 h keine unbegrenzte Laufzeit. |
| `pause_band` | Die Ausgabezeit hebt sich bei gemeinsamer Uhr aus dem offenen Paarfenster heraus. Die Kopie muss früher eintreffen, die Differenz zur Wirkung muss kleiner als die Spurbreite sein. | Eine Verzögerung von null relativ zur Kopie ist ausgeschlossen. Abweichende Bindungsregeln bei Gleichzeitigkeit separat abgleichen. |
| `pause_can_destroy` | Ankunft 3, Wirkung 5, Breite 4. Zwei zusätzliche Einheiten führen zur Grenze 7. | Eine vor der Wirkung eingefügte Pause kann eine Paarung aufheben. Das Beispiel trifft keine Aussage über das ganze Gewebe. |
| `cue_confound` | Ein Modell reagiert auf die Handlung, das andere auf einen gleichzeitigen Außenreiz. Beim Aussetzen der Handlung trotz Außenreiz divergieren sie. | Eine zeitlich zulässige Paarung allein zeigt keine Wirkung eigener Handlungen. |

Alle Zeiten im Paarfenster sind natürliche Zahlen in einer vorab
vereinheitlichten Einheit. Der Test mit `tick` verbraucht eine Einheit
pro leerem Schritt bis zur Untergrenze null. Nach dem Impuls 5 und
zwei leeren Schritten steht der Zustand bei 3. Ein Neustart vor den
beiden leeren Schritten ergibt 0. Das Beispiel trennt Fortsetzung,
Reset und eine Pause ohne Fortschritt der Modellzeit.

Für optionale lokale Stabilisierung aus
[LR-0084](LocalDynamics.md) sind die aktuellen Kontaktlisten,
Reserven und Schwellen Teil des Zustands. Die dort bewiesene
Gewichtsobergrenze an einem Fensterende kann weder beim Wiederanlauf
die übrigen Zustandsfelder ersetzen noch die Aktivitätsprüfung über
mehrere Fenster garantieren.

## Gemeinsame Befunde und erworbene Zuordnungen

[Joint](../lean/Research/Integrated/Joint.lean) verwendet zwei Arten
von Schlüsseln. Für die fünf Tests ist ein Element der Grundmenge eine
Sitzung. Bei den Zuordnungen ist es ein Prüffall innerhalb dieser
Sitzung, etwa eine Handlung in einem Kontext mit derselben erwarteten
sensorischen Folge. Beides wird vor Auswertung festgelegt.
Mengenbildung entfernt Duplikate. Fehlende Messungen gesondert
ausweisen und keinesfalls als Treffer eintragen.

Eine einfache Auswertungsregel für die Zeitstufen lautet, dieselbe
Sitzungskennung bis zur längsten tatsächlich erreichten Dauer zu
führen. Der Versuch mit 60 s und dessen Fortsetzung auf 600 s zählen
dann als eine Verlaufsgeschichte mit zwei Messpunkten. Ein zweiter,
frisch initialisierter Versuch mit demselben Seed erhält eine eigene
Kennung. Die Laufzeit muss aus den beobachteten Schritten folgen,
auch wenn die Ausführung schneller oder langsamer als in Echtzeit war.

| Satz | Annahmen und Schluss | Prüffrage und Grenze |
|---|---|---|
| `joint_iff` | Eine zugelassene Sitzung gehört genau dann zum Ergebnis, wenn ihre Kennung in allen fünf Testmengen vorkommt. | Kein Austausch von Verläufen bei identischem Netzstart. Der Beweis kontrolliert die Zuverlässigkeit des Schlüssels nicht. |
| `failure_bound` | Gemeinsame Erfolge plus Ausfälle über alle Kriterien sind mindestens so zahlreich wie die Sitzungen. | Doppelt gezählte Ausfälle können die Grenze schwächen. |
| `guarantee` | Ist die Ausfallsumme kleiner als die Sitzungszahl, gibt es einen gemeinsamen Erfolg. | Das Kriterium ist hinreichend. Dieselbe Sitzung kann alle Kriterien verfehlen und damit mehrere Ausfälle erzeugen. |
| `isolated_passes` | Fünf Sitzungen, fünf verschiedene Einzelverluste, je vier Treffer und kein gemeinsamer Treffer. | Diese Konstruktion erreicht die Untergrenze. Einzelquoten ersetzen keine gemeinsamen Kennungen. |
| `durable_iff` | Eigene Exposition und Erfolg nachher sowie später bei Misserfolg vorher charakterisieren den behaltenen Neuerwerb. | Die gleiche Kennung muss in allen Proben dieselbe Zuordnung bezeichnen. |
| `exposure_bound` | Die Zahl selbst erlebter und erhaltener neuer Treffer liegt höchstens bei der Zahl aller neuen Treffer. | Für eine Quote unter eigenen Erfahrungen den Nenner ebenfalls auf eigene Exposition einschränken. Dessen Wert null ergibt keine definierte Rate. |
| `endpoint_relearning` | Der bei Erwerb und am Ende getroffene Fall 1 fehlt in einer Zwischenprobe mit Treffer 2. | Eine Zwischenprobe mit unveränderter Trefferzahl kann vollständigen Identitätswechsel verdecken. Wiedererwerb ist eine mögliche Erklärung. |

Die Definitionen `acquired`, `kept` und `retentionRate` stammen aus
[LR-0075](../lean/Research/Temporal/Acquisition.lean). Mit einer auf
eigene Exposition eingeschränkten Nachher-Menge liefert
`retentionRate prior (own ∩ post) later` die passende Quote. Ohne
Kontrollarm kann sich auch eine zufällige Veränderung der Antworten
als beobachteter Neuerwerb niederschlagen.

## Gepaarte Exploration

[Exploration](../lean/Research/Integrated/Exploration.lean) setzt
stabile Funktionskennungen, dieselbe Anzahl von Gelegenheiten oder
ein vorab gewähltes gemeinsames Zeitbudget sowie Paare mit gleichem
Netz- und Umgebungsstart voraus. Mehrfaches Auslösen derselben
Funktion ändert die Mengen nicht.

| Satz | Annahmen und Schluss | Prüffrage und Grenze |
|---|---|---|
| `breadth` | Ein positiver Paarunterschied liegt genau dann vor, wenn mehr Funktionen ausschließlich im aktiven als ausschließlich im eingefrorenen Arm auftauchen. | Schon ein vorübergehender Zufallstreffer kann die Differenz ändern. |
| `aggregate_balance` | Über vollständige Paare entspricht die Differenz der Summen der Funktionszahlen der Differenz beider Summen exklusiv erreichter Funktionen. | Beide Summen sind mit Paargewicht eins definiert. Ein Gesamtgewinn sagt wenig über die Streuung. |
| `pooled_mirage` | Zwei aktive Sitzungen erreichen je eine andere Funktion. Beide Kontrollen erreichen dieselbe einzelne Funktion. Die Vereinigung wächst trotz Gleichstand in jedem Paar. | Die Zusammenfassung aller Funktionskennungen über Seeds beantwortet eine andere Frage. |
| `crossed_seeds` | Zwei diagonale Startpaare und zwei entgegengesetzte Kombinationen enthalten dieselben Einzelstarts, aber kein gemeinsames Paar. | Beide Seeds und Wiederholung gemeinsam abgleichen. Fehlende Partner zählen und ausweisen. |

Diese Rechnungen begründen weder eine Signifikanzschwelle noch ein
motiviertes Handeln. Ein Vergleich gegen deaktiviertes Lernen
isoliert nur die vorab festgelegte Änderung des Systems, sofern die
übrigen Randbedingungen kontrolliert sind. Für Aussagen über
Zufallsaktivität sind Umfang und Verteilung der Aktionen als mögliche
Erklärungen gesondert zu prüfen.

## Ausführung

Aus dem Wurzelverzeichnis von NERVA_Math genügen für die gezielte
Prüfung die ersten beiden Aufrufe. Der vollständige Lauf enthält auch
die vorherigen Versuche, den Katalog und die Prüfung interner Verweise.

```sh
lake build Research.Integrated
lake env lean -DwarningAsError=true research/validation/CheckIntegrated.lean
LEAN_NUM_THREADS=3 bash check.sh
```
