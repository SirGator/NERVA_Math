# Wann stabilisieren sich selbst gelernte Wortgruppen?

[Lean-Modul](../lean/Research/Model/CategoryMemory.lean) ·
[Ausführbare Prüfung](../validation/ReplayCategoryMemory.lean) ·
KM-770 bis KM-799 · [Teilaufträge](TreeAssembly.md)

## Konkurrenz und Kontaktänderung

Ein Worttyp liefert das binäre Kontextprofil bᵢ. Sein Beitrag
xᵢ = mᵢ bᵢ hat die feste positive Masse mᵢ. Bei der Zuordnung a
speichert jede Zelle j die Summe sⱼ aller ihr zugewiesenen Beiträge.
Für die Konkurrenz wird diese Summe auf die Länge eins normiert.
Eine leere Zelle erhält die Nullrichtung.

Als internen Wert verwenden wir die Summe der Längen aller sⱼ.
Das ist eine Variante des sphärischen k-Means-Verfahrens nach
[Dhillon und Modha](https://www.cs.utexas.edu/~inderjit/public_papers/concept_mlj.pdf)
mit diskreten Wortprofilen und expliziter Gewichtung.

1. `regroup` schreibt die Summe der Projektionen über die Wörter
   als Summe der Projektionen über die Zellen.
2. `optimum` und `majorant` beweisen, dass die Richtungen aus den
   Gruppensummen diesen Wert bei fester Zuordnung maximieren.
3. Bevor die Kontakte neu aufgebaut werden, vergleichen alle Wörter
   dieselben alten Richtungen. Nur strikte Verbesserungen erlauben
   einen Wechsel. Bei mindestens einem Wechsel steigt der Wert
   streng (`strict_gain`). Auch nach dem Kontaktaufbau bleibt der
   Gewinn erhalten.
4. Eine endliche Menge von Wörtern und Kategorien lässt nur endlich
   viele Zuteilungen zu. `finite_stage` erzwingt einen ersten
   unveränderten Schritt. Bei unveränderter deterministischer
   Fortschreibung bleibt der Zustand dann erhalten (`permanent`).
   Für veränderte Lernumgebungen gilt diese Folgerung nicht direkt.

## Exakter Vergleich der Zellen

Der Strom ist das Skalarprodukt des binären Musters mit der
unnormierten Zellensumme. Für nichtnegative Ströme A und B und
Normquadrate D und E gewinnt B genau dann, wenn
A² max(1,E) < B² max(1,D). Das Kreuzprodukt vermeidet
Gleitkommafehler bei der Normierung. `wins_iff` beweist diese
Äquivalenz, `retained` den Vorrang der bisherigen Zelle bei
Gleichstand. `calibrated` und `scan_gain` verbinden die berechneten
Ströme unter den angegebenen Voraussetzungen mit dem geometrischen
Zielwert.

Die Nachrechnung erhält für jede Population aktive Kanalnummern,
ganzzahlige Massen, Startwörter und die aufgezeichneten Zuteilungen.
Sie baut die Summen und Normquadrate auf, prüft jeden Sieger mit
`scan` und fordert eine unveränderte letzte Entscheidung für alle
Wörter. Die folgenden Schritte zählen ab der ersten Zuteilung.

| Eingabe | Gruppen | Wörter | Schritte bis zur stabilen Belegung | Wechsel insgesamt |
|---|---:|---:|---:|---:|
| MTOP | 32 | 8 950 | 22 | 7 912 |
| MTOP | 128 | 8 950 | 26 | 7 585 |
| MASSIVE | 32 | 7 274 | 21 | 5 537 |
| MASSIVE | 128 | 7 274 | 37 | 5 819 |

Der Versuch im Schwesterprojekt `NERVA_Modell/research/category_memory`
verwendet für die Rollen die vorab festgehaltene Belegung nach
16 Schritten. Der weitere Verlauf dient der Prüfung. Die Zuordnung
vom Text zu den Profilen und die native Simulation sind außerhalb
des Beweises. Die Nachrechnung verwirft zusätzlich einen falschen
Sieger und eine ungültige Gruppenadresse.

## Welche Abstraktion bleibt erhalten?

`recoverable` gibt ein scharfes Kriterium für einen Leser, der nur
die Gruppe als Eingang erhält. Das gewünschte Ziel muss innerhalb
jeder Gruppe konstant sein. Dann existiert bei nichtleerer Zielmenge
ein korrekter Leser. `maximal_collision` liefert ein Gegenbeispiel
zur Vermutung, ein optimaler interner Wert reiche dafür aus.
Zwei Wörter mit identischem Profil können zusammen das Maximum
erreichen und trotzdem unterschiedliche Zielrollen benötigen.
Die Anwendung erhält deshalb zusätzlich das Wort und seine Umgebung.
`refinement` beschreibt dabei die Möglichkeit, Informationen
beizubehalten. Ob der Unterricht diese Möglichkeit nutzt, verlangt
eine Messung.

`matched_shuffle` erklärt den Kontrollvergleich. Werden Gruppenpaare
nur zwischen Wörtern gleicher Häufigkeit vertauscht, bleiben
Gruppengrößen und die Anzahl der Vorkommen pro Gruppe erhalten.
Die Umgebung und die beim Rollenlernen tatsächlich belegten Kontakte
dürfen sich ändern.
