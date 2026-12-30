# Welche Stellen einer Folge müssen bis zur Antwort wirksam bleiben?

Für den [Versuch mit Dreierfolgen](https://github.com/SirGator/Nerva-Token/blob/3c00fc9/docs/benchmarks/dialog-words-serial-protocol.md)
gibt es sechs Zeichen und eine feste Abschlussmarke. Wenn ein deterministisches
Netz bei der Auswahl der Antwort nur zwei feste Positionen berücksichtigt,
kann es auf einer Hälfte höchstens **30 von 60** vollständigen Antworten
richtig erzeugen. Das gilt auch dann, wenn die ersten ein oder zwei
Ausgabeschritte bereits wieder als Eingabe gedient haben.

## Aufbau des Nachweises

Im [Lean-Modul](../Token/Memory/SerialOrder.lean) sind `0,…,5` die sechs
Buchstaben nach Umbenennung. Für jedes `i` zwischen 0 und 4 bilden
`i,i+1,5` und `i,i+1,i+3` je eine ungeordnete Übungsmenge, die Additionen
jeweils modulo fünf. Die Zugehörigkeit eines Tripels verschiedener
Zeichen hängt nur davon ab, ob alle drei in demselben Block vorkommen.
Die drei Positionen lassen sich daher in jeder beliebigen Reihenfolge
als zwei feste und eine veränderliche Stelle betrachten.

* `pairs_size` und `distinct` prüfen die 30 verschiedenen geordneten
  Paare der beiden festen Stellen.
* `balanced` prüft im Lean-Kernel für jede Hälfte und jedes Paar, dass
  genau zwei verschiedene Zeichen die dritte Stelle ausfüllen können.
  Die [Tests des Datengenerators](https://github.com/SirGator/Nerva-Token/blob/3c00fc9/docs/benchmarks/tools/test_dialog_word_serial.py)
  prüfen die tatsächlichen Slot-Kombinationen für alle sechs Startwerte.
* `one_pair` beschränkt die Zahl richtiger Antworten pro Paar auf eins
  plus den Indikator, dass die beiden Zustände verschieden sind.
  Dieselbe deterministische Ausgabefunktion kann vom selben Zustand aus
  nicht beide unterschiedlichen Zeichen an derselben Stelle erzeugen.
* `state_bound` summiert zu Erfolg ≤ 30 + Zahl der unterscheidbaren
  Zustandspaare. `missing_position` ist der Spezialfall einer Ausgabe,
  die nur die festen Stellen in ihrem Zustand berücksichtigt.
* `generation` verwendet die [rekurrente Fortsetzung mit Rückkopplung](../Token/Memory/ContextualGeneration.lean).
  Die Zeichenausgabe an einer beliebigen festen Position ist eine Funktion
  des Zustands nach der Eingabe. Die Korrektheit darf weitere Bedingungen
  wie eine exakte Abschlussmarke verlangen.

## Was aus einem Messwert folgt

Bei 46 korrekten Antworten müssen sich mindestens 16 der 30 Paare in
ihrem Zustand unterscheiden. Das gilt getrennt für jede der drei
Positionen. Der vollständige Zustand enthält alles, was die deterministische
Fortsetzung beeinflusst. Das Argument unterscheidet keine Speicherarten
und liefert keine Mindestdistanz zwischen zwei Zuständen. Es bewertet
auch keine einzelne Zelle und keine Strategie, die ihre beobachteten
Stellen von der Eingabe abhängig auswählt.

~~~sh
lake env lean -DwarningAsError=true Token/Memory/SerialOrder.lean
lake build Token
~~~
