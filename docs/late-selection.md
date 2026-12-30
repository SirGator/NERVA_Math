# Wie viele Wörter muss ein Netz für eine späte Wahl auseinanderhalten?

Im [Wortversuch](https://github.com/SirGator/Nerva-Token/blob/1a41f66/docs/benchmarks/dialog-words-serial-selection-protocol.md)
endet die gemeinsame Eingabe zunächst nach dem zweiten Wort.
Erst der nächste Reiz verlangt das erste oder zweite Wort. Wir fragen,
wie viele Zustände zu diesem Zeitpunkt für fehlerfreie Antworten
mindestens unterscheidbar sein müssen.

## Ein Zustand verzweigt in zwei beobachtbare Antworten

Sei `p = (u, v)` ein geordnetes Paar verschiedener Wörter. Der Zustand
`state p` umfasst alle neuronalen und synaptischen Zustände und jede
andere Größe, die spätere Ausgaben beeinflussen kann. `branches` führt
von diesem Zustand aus zwei feste Fortsetzungen aus, jeweils mit der
eigenen Rückkopplung der erzeugten Zeichen. Beide Zweige beginnen
am gleichen Punkt. Sie werden in getrennten Versuchen beobachtet.

Im [Beweis](../Token/Memory/LateSelection.lean) sind `n` die Anzahl
geprüfter geordneter Paare, `B` die Zahl der Paare, für die beide
Anweisungen stimmen, und `D` die Zahl verschiedener beobachteter
Antwortpaare. Eine fehlende Endmarke darf ein einheitliches
Fehlersymbol erhalten. Dann gilt

~~~text
B ≤ D ≤ Anzahl der verschiedenen Zustände vor der Ziffer.
Anzahl aller richtigen Einzelausgaben ≤ n + D.
~~~

Jedes vollständig richtige Paar bildet sich wieder auf sich selbst ab.
Eine gemeinsame Zustandsabbildung kann die Zahl der unterscheidbaren
Antwortpaare nur verkleinern oder erhalten. Die Summe der beiden
Treffermengen zählt ihre Vereinigung einmal und ihren Schnitt
ein weiteres Mal. Das ergibt die zweite Grenze.

## Bedeutung der Reihenfolge

Bei vollständiger Leistung auf allen geordneten Paaren verschiedener
Wörter aus einer Menge der Größe `m` muss das Zustandsbild genau
`m² − m` Elemente haben. Bei 60 Wörtern sind das **3.540**.
Eine große Zahl unterschiedlicher Antworten allein garantiert keine
richtige Zuordnung. Insbesondere können auch falsche Antworten
unterschiedlich ausfallen.

Wird die Ziffer schon vor den beiden Wörtern genannt, reicht als
abstraktes Beispiel am Ende der Eingabe das gewählte Wort selbst.
Damit entfallen die 3.540 als notwendige Bedingung für diesen
Zeitpunkt. `early_witness` ist ein mathematisches Beispiel.
Der NERVA-Graph erhält in beiden Versuchen ausschließlich seine
festen Eingabereize. Weder der Aufbau einer solchen Kodierung
während des Lesens noch ihre Erlernbarkeit folgen aus dem Beispiel.

Die Grenzen gelten für eine deterministische Fortsetzung ohne
weiteren Zugriff auf die ursprünglichen Wörter. Sie messen weder
eine Zellzahl noch den Speicherbedarf in Bytes. Bei zufälligen
Ausgaben reicht die bloße Verschiedenheit zweier Stichproben
nicht für den Rückschluss auf verschiedene Anfangszustände.

## Wie viel Zeit hat die letzte Anweisung?

Die [Messung an vier Graphen](https://github.com/SirGator/Nerva-Token/blob/1c8eb2b/docs/benchmarks/dialog-words-serial-selection.md)
zeigt bei einer späten Ziffer denselben Anfang für beide Anforderungen.
Für diesen Fall verbindet `first_letters` die lokale
[Signallaufzeit](answer-delay.md) mit dem Ergebnis einer vollständigen
Auswahl. Vorausgesetzt sind identische Zustände vor dem Reiz, Änderungen
nur an Eingabeports, lokale Übergänge im Sinne von `Coupled`, getrennte
Ports, kein direkter Pfad von einem Eingang zu einem Ausgang über eine
einzige Synapse und dieselbe deterministische Ausgaberegel.

Im Zifferntakt und einem weiteren Takt sind die Ausgabeneuronen dann
gleich. Damit müssen bei zwei richtigen Antworten in dieser Orientierung
die Zielwörter mit demselben Zeichen beginnen. Über falsche oder
unvollständige Antworten ist hier keine Annahme nötig.

Sei `n(a)` die Zahl der Wörter mit Anfang `a`. `shared_initial` beschränkt
die Zahl beidseitig richtiger **geordneter** Paare auf die Summe von
`n(a) × (n(a) − 1)`. `group_bound` zählt die beiden Richtungen jeder
erfolgreichen Vierergruppe getrennt. Damit liefert `six_by_ten` bei
sechs Anfängen mit je zehn Wörtern höchstens 270 vollständige
**ungeordnete** Paare pro Netz. Der Schluss gilt unabhängig von der
Zahl der in der Vorgeschichte unterscheidbaren Zustände. Für einen
dritten Takt folgt daraus keine Aussage über den Erfolg.

~~~sh
lake env lean -DwarningAsError=true Token/Memory/LateSelection.lean
lake build Token
~~~
