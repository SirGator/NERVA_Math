# E-24 · Hemmwege nach Schwellenabstand auswählen

[E-22](E-22-functional-inhibition.md) · [E-23](E-23-structural-evidence.md) ·
[Versuchscode](../../../NERVA_Modell/research/intrinsic/learned_inhibition_margin.py)

## Modell und Kriterien

Für jede Ausgabe des Zweibitmodells aus E-22 gibt es drei
mögliche Hemmwege. Je einer reagiert auf den Hintergrund,
den eigenen Hinweis oder den konkurrierenden Hinweis.
Die Kandidaten haben dieselbe feste Stärke für die beiden
Hinweistypen. Funktionsetiketten an den Kontakten werden
bei der Auswahl nicht abgefragt. Jeder Empfänger erhält
separat eine kontrollierte Sollentscheidung.

Eine Variante mit einem zusätzlichen Weg wird auf derselben
Eingangsserie mit dem momentanen Zustand verglichen.
Die Güte ist der Abstand zwischen dem niedrigsten
Potenzial mit Sollimpuls und dem höchsten Potenzial ohne
Sollimpuls. Es wird nur der Kandidat mit der größten
bestätigten Verbesserung gewählt. Die strukturelle
Änderung erfolgt nach drei bestätigenden Serien mit jeweils
gleichem niedrigem, aber unterschiedlichem hohem Hintergrund
von 19/16, 20/16 und 21/16.
Jeder Vergleich danach benutzt den geänderten Graphen.
Der halbe Abstand ist der gemeinsame Schwellenabstand
bei einer Schwelle in der Mitte. Ist der Abstand negativ,
trennt keine einzelne Schwelle die beiden Klassen.

Das Training enthält die acht E-22-Muster mit Hintergrund
null oder 5/4. Die Prüfung umfasst 48 Kombinationen mit
den vier Hinweismustern, Hintergrund null, 9/8 oder 11/8
und unabhängig um ±1/16 veränderten erregenden
Hinweisstärken. Für beide Varianten werden die Schwellen
ausschließlich aus Trainingsbeobachtungen gewählt.
Die gelernte Variante muss die beiden nützlichen Wege
je Empfänger auswählen, einen positiven Schwellenabstand
erzielen und alle Prüfgruppen korrekt ausgeben. Die
Vergleichsvariante hemmt jede Ausgabe um einen festen
Betrag und erhält dieselben Mess- und Prüfmuster.

## Ergebnis

| Variante | Schwellenabstand im Training | Kleinster Abstand im Test | Korrekte Ausgaben |
| --- | ---: | ---: | ---: |
| Ausgewählte Hemmwege | 0,50 | 0,25 | 48/48 |
| Gleichmäßige Hemmung | −0,375 | −0,5625 | 20/48 |

Beide Ausgaben wählten zuerst die Hintergrundhemmung und danach
die Hemmung des konkurrierenden Hinweises. Die Prüfung hielt
die Topologie und die gelernten Schwellen fest.
[Lean](../lean/Research/LocalDynamics/ReadoutMargin.lean)
beweist, dass der Mittelpunkt der Klassenextrema den gemeinsamen
Abstand maximiert. Störungen mit kleinerem Betrag lassen die
Entscheidung unverändert. Im Zweibitmodell ist der gesamte
Betrag der geprüften Störung höchstens 1/4.

Die Auswahl nutzt kontrollierte Sollimpulse und vorgegebene
Kandidatenstärken. Geprüft wurde, ob ein lokaler Vergleich
geeignete Pfade auswählt. Der Erwerb der Hemmstärken und die
eigene Erzeugung des Sollsignals bleiben offen.

Aufruf aus `NERVA_Modell/research`.

```bash
python3 -B -m intrinsic.learned_inhibition_margin /tmp/nerva-e24.json
```
