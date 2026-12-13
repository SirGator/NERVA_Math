# Wann reicht die Hemmung für eine vollständige Antwort?

[Lean-Modul](../lean/Research/Model/ResponseMemory.lean) ·
[Nachrechnung](../validation/ReplayResponseMemory.lean) ·
KM-830 bis KM-859 · [Zweisprachiger Leser](ContinualReader.md)

## Aufgabe und Annahmen

Ein Schreiber erhält k Adressen. Zwei gleiche Werte an verschiedenen
Stellen zählen als zwei Adressen. In jedem der k vorgegebenen Schritte
gewinnt ein Kandidat mit maximalem Wert. Der Antrieb d darf von allen
früheren Beobachtungen und Wahlen abhängen. Er liegt zwischen −e und
1+e. Der Wert einer Adresse ist d−g·p, wobei p ihre Hemmspur ist.
Zu Beginn ist jede Spur null. Nach einem Schritt ist die nächste
Spur r·(p+1) für die gewählte Adresse und r·p für jede andere.

Alle Größen sind rational. Die Annahmen sind 0 ≤ r ≤ 1 und g,e ≥ 0.
Die Verstärkung g, die Zeitkonstante und die Zahl der Schritte werden
von außen vorgegeben. Die Wahl der nächsten Adresse ist eine von der
Wortbildung getrennte Aufgabe.

## Scharfe Grenze

`safe_iff` betrachtet alle bisher duplikatfreien Verläufe auf natürlichen
Adressen bis zur Länge n ≥ 1, alle zulässigen Antriebe und jeden
Gleichstand. Kein Gewinner ist eine schon gewählte Adresse genau dann,
wenn

$$g r^n > 1+2e.$$

Jede belegte Adresse hat mindestens die Spur rⁿ. Ist die Ungleichung
erfüllt, liegt selbst die stärkste belegte Adresse unter jeder freien.
Auf freien Adressen ist der Antrieb unverändert. Damit sind die Gewinner
genau dieselben wie bei festem Ausschluss aller früheren Wahlen, solange
eine freie Adresse existiert. Das gilt auch bei wechselnder Reihenfolge
der übrigen Kandidaten.

Für die Gegenrichtung lasse die älteste Adresse nur einmal vorkommen.
Ihre Spur erreicht die Untergrenze exakt. Gib ihr den stärksten und
allen anderen den schwächsten Antrieb. Bei g·rⁿ ≤ 1+2e bleibt die alte
Adresse ein möglicher Gewinner. Das schließt eine Garantie für alle
Gleichstände aus. Ein bestimmter Lerner kann solche Antriebe vermeiden.

## Vollständigkeit und ihre Grenze

`run_complete` überträgt die hinreichende Bedingung auf einen endlichen
Adressraum. Für k Schritte mit k Adressen genügen n=k−1 frühere Wahlen.
`copy_perm` erhält die Multimenge der Werte, einschließlich gleicher
Beschriftungen. `role_ambiguity` zeigt an zwei verschiedenen Werten,
dass eine Permutation die Reihenfolge und damit etwa eine Zuordnung von
Start und Ziel ändern kann. Ein zusätzlicher Schritt muss bei k Adressen
eine davon wiederholen. Keine dieser Aussagen erzeugt ein Stoppsignal.

Bei r=15/16, g=2 und e=0 sind bis zu zehn frühere Wahlen sicher.
Elf liegen außerhalb der Garantie. Bei r≤5/8 können bereits zwei
frühere Wahlen zu viel sein. `response_nine` erlaubt bei r≥15/16 und
g=2 einen Fehler e=9/100 für bis zu neun Adressen. Bei n=8 beträgt die
Mindesthemmung rund 1,1934 gegenüber einer Antriebsspanne von 1,18.

## Brücke zum Versuch

Das Beispiel `fast_memory/phrases.rs` im Schwesterprojekt NERVA_Modell
verwendet 1 ms pro Wahl und für die lange Spur 16 ms Zeitkonstante.
Pro Modus gab es 12 626 Testfälle mit 1 474 verschiedenen Strukturen.
Bei gleicher Struktur haben unterschiedliche Werte dieselben Eingänge
nach der kanonischen Sortierung. Nur eine Rechnung pro Struktur geht
in die Nachrechnung ein.

Der Export `response_memory/verify.py` liest die gespeicherten
Gleitkommazahlen als ganzzahlige Vielfache von 2⁻¹⁴⁹. Die Nachrechnung
baut eine eigene rationale Spur P mit dem Faktor 15/16 auf. Zum
tatsächlichen Endwert z setzt sie D = z+2P. Damit hat z exakt die
Form D−2P. Alle D müssen zwischen −0,09 und 1,09 liegen. Die Rechnung
benötigt keine Gleichsetzung einer gerundeten Exponentialfunktion mit
15/16. Sie prüft außerdem Maximalwahl, Gleichstandsregel, Vollständigkeit
und Übereinstimmung mit hartem Ausschluss.

In beiden Modi waren es je 3 001 Schritte mit 8 021 Kandidaten. Der nach
oben auf Millionstel gerundete maximale Abstand zwischen D und dem
gespeicherten normierten Antrieb betrug jeweils 0,018296. Alle Prüfungen
bestanden. Eine manipulierte Moduskennung wurde abgewiesen. Die größte
Teststruktur enthielt acht Werte. Neun sind durch den Satz und den
synthetischen Rust-Test abgedeckt.

Der Prüfer ist ein ausführbarer Test. Die Zuordnung von Strukturen,
der Export und die Implementierung der Zellen sind außerhalb des
Lean-Beweises. Die formalen Sätze verwenden weder den Datensatz noch
empirische Erfolgsquoten als Prämissen.
