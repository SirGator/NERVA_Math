# Wenn eine zweite Lesart die erste Wahl ändern darf

[Lean-Modul](../lean/Research/Model/RoleFeedback.lean) · KM-700 bis KM-724 ·
[ausführbare Nachrechnung](../validation/ReplayRoleFeedback.lean)

Im Schwesterprojekt `NERVA_Modell/research/role_feedback` liefert
der Absichtsleser zwei Kandidaten. Der Rollenleser markiert Angaben
unter jeder dieser beiden Annahmen. Eine weitere Schaltung bewertet
die Absichten aus dem so veränderten Satz. Die ursprüngliche
Reihenfolge der Kandidaten bleibt für die folgende Rechnung fest.

## Schaltgrenze und Rundung

a ist der Vorsprung der ersten Wahl, b der gerichtete Vorsprung
der zweiten Wahl auf dem Rückweg. Mit Verstärkung g und zusätzlicher
Hemmung h lautet die Entscheidung

```
Wechsel  ↔  g · b > 8 · a + h
```

Der Versuch rundet die beiden Abstände in Einheiten von 1/1024.
Das Rust-Relais erhält eine gleichzeitige erregende und hemmende
Wirkung. Die Summe ist ganzzahlig, die Feuerschwelle 0,5.
Der unveränderte Abstand erscheint auf der hemmenden Seite.
Beim Gleichstand bleibt die erste Antwort erhalten. Für g ≥ 0 und
je höchstens eine halbe Einheit Rundungsfehler beträgt die Abweichung
der Nettowirkung höchstens (g + 8) / 2. Die Sätze über Rundung
gelten dort, wo die Begrenzung auf 65 535 den Abstand nicht
verändert. In beiden ausgewerteten Hauptläufen lag keine der beiden
gemessenen Differenzen an der Begrenzung.

## Wann die Rückkopplung pendelt

x und y sind die beiden booleschen Entscheidungen bei Verwendung
der Rollen der ersten bzw. zweiten Absicht. Wahr bedeutet jeweils
die Wahl der zweiten Absicht. Die Abbildung des vorherigen Zustands
auf den neuen hat keinen Fixpunkt genau für x wahr und y falsch.
Dann wechseln gerade und ungerade Schritte für beliebig viele
Wiederholungen. Für dauerhaften Wechsel ab dem ersten Schritt
müssen beide Bewertungen die zweite Wahl tragen. Das ist bei
nichtnegativer Verstärkung gleichbedeutend mit einer einzigen
Schaltung auf dem kleineren der beiden Rücksignale.

Das Modell setzt feste Angebote und eine unveränderte Auswertung
beider Sichten voraus. Die Analyse betrifft die Gegenprobe bei
Wiederholung. In der Anwendung wird nur ein Wechsel vollzogen.

## Kleinste Schutzschwelle

Für ein festes g hat jede Anfrage den Wert s = g · b − 8 · a.
Sei H der größte Wert s auf den Anfragen, bei denen genau die
erste Antwort stimmt, mindestens aber null. Bei jeder nichtnegativen
Schwelle unter H wird mindestens eine vorher richtige Antwort
beschädigt. Die Schwelle H blockiert alle solchen Wechsel.

Der Satz `separable` zeigt, dass sich alle angebotenen Treffer genau
dann gemeinsam erreichen lassen, wenn jede allein richtige zweite
Antwort den Wert H strikt übertrifft. Schon ein einziges Paar mit
verkehrter Rangfolge widerlegt die Möglichkeit. Mit größerer Schwelle
können nur weitere Wechsel entfallen. H maximiert damit für festes g
die Zahl der rettbaren Treffer unter der Bedingung null Verluste.
H wird mit den richtigen Antworten bestimmt und dient ausschließlich
der Diagnose auf den vorgelegten Beispielen.

## Kontakt mit Messdaten

Für jede Anfrage stehen neun ganze Zahlen in `trials.csv`.
Es sind der ursprüngliche Abstand, beide möglichen Rückdifferenzen,
die beiden Trefferbits der vollständigen Angebote, die beiden
Wechselbits sowie die Trefferbits der einmaligen und der
abgesicherten Entscheidung. Aus dem Mathematikprojekt heraus
lässt sich die MTOP-Messung mit diesem Aufruf prüfen.

```bash
lake build Research.Model.RoleFeedback
lake env lean -DwarningAsError=true --run research/validation/ReplayRoleFeedback.lean "$MTOP_TRIALS" 32 4096
```

Für die MASSIVE-Messung gelten g = 2 und h = 0. Die Nachrechnung
verwendet `fire`, `hit`, `protect` und `count` direkt aus dem
Beweismodul. Sie prüft jede Umschaltung und die Ergebnisse für
alle 33 ganzzahligen Verstärkungen von 0 bis 32.

| Messung | Anfragen | Erste richtig | Zweite richtig | Einmalig | Bei Zustimmung beider | Zyklen | Maximaler Zugewinn ohne Verlust |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| MTOP de | 3 549 | 2 461 | 90 | 2 473 | 2 473 | 3 | 6 |
| MASSIVE de | 2 974 | 1 839 | 176 | 1 845 | 1 844 | 3 | 3 |

Für jede Anfrage kann höchstens eines der beiden Angebote vollständig
richtig sein, da sie verschiedene Absichten enthalten. Bei Enthaltung
sind beide falsch. Auf MTOP ergeben sich maximal 2 551 vollständige
Treffer, 71 weniger als die gemessene Referenz. Diese obere Grenze
betrifft genau die gegebenen zwei vollständigen Angebote. Andere
Markierungen oder weitere Kandidaten ändern die Voraussetzung.

Die Nachrechnung bestätigt die Verarbeitung ab den eingespeisten
Differenzen und Trefferbits. Die Entstehung der Signale im
Fließkommamodell und die Richtigkeit der Annotationen werden
dadurch nicht formal bewiesen.
