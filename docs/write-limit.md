# Wann die synaptische Begrenzung unerreichbar bleibt

Die [allgemeine Schranke](../src/NERVA/Dynamics/WriteLimit.lean)
verwendet die bestehende lokale Schreibregel mit einem anderen
Koeffizientensatz. Sie lässt zu, dass sich bei jeder Freigabe
sowohl der Reiz als auch sein Vorzeichen ändern. Für den
Spurwert \(s\) und die vorzeichenbehaftete Koaktivität \(e\)
mit \(|e|\le 1\) setzen wir

\[
z = \frac{s}{1/1000+|s|},\qquad
g(e,s)=\sigma(-1/2+12|e|-6|z|-12ez),\qquad
s' = s+\frac{117}{800}\,g(e,s)e.
\]

Der Faktor ist das Produkt aus Schreibstärke \(13/20\) und der
Framework-Konstanten \(9/40\). Bei unverändertem Betrag öffnet
ein Vorzeichenwechsel die Schreibregel stärker, sofern die bisherige
Evidenz das Vorzeichen der Spur hatte (`reversal`).

## Ohne Annahme über die Folge der Reize

Bei \(|s|\ge 1/20\) ist \(|z|\ge 50/51\). Im gleichgerichteten Fall
ist das Argument der logistischen Funktion höchstens −6 und damit
\(g\le 1/400\). Eine solche Freigabe vergrößert den Betrag um
höchstens \(3/8000\). Im entgegengesetzten Fall kann die Änderung
die Spur auch über null hinaustragen. Dann bleibt der neue Betrag
unter \(117/800\). Aus kleineren Ausgangsbeträgen gelangt man in
einem Schritt höchstens bis \(157/800\).

`candidate_bound` verbindet die drei Fälle. `advance` erlaubt die
Iteration. Aus einer leeren Spur folgt nach \(k\) Freigaben

\[
|s_k|\le \frac{157}{800} + k\,\frac{3}{8000}.
\]

## Brücke zur tatsächlichen Freigabe

Die [Anwendung auf das Tokenmodell](../Token/Memory/WriteLimit.lean)
zeigt in `realized` und `clip_form` die Identität mit dem bisherigen
`synapticTraceStep` bei Erhaltung 1 einschließlich seiner Kappung.
`run` behandelt die Folge freigegebener vorzeichenbehafteter Produkte.
`from_rest` nutzt den [lokalen Freigabezähler](../Token/Memory/LocalWrite.lean).
Ein zu Beginn unbewaffneter Detektor kann in 3.072 Takten höchstens
1.536-mal freigeben. Für jede Synapse setzen wir höchstens einen
Schreibvorgang pro solcher Freigabe voraus. Jeder Präfix des Laufs
erfüllt dann die gleiche Schranke von \(3089/4000=0{,}77225\).
Die Beschränkung auf \([-0{,}9,0{,}9]\) verändert dabei keinen Wert.
Bei drei Takten pro Token entspricht dies 1.024 Ereignissen samt
möglichen Antwortmarkern und Ausgaben.

Das Ergebnis gilt für reelle Arithmetik. Es ist weder ein Fehlerbudget
für Gleitkommaoperationen noch eine Garantie für Relevanz, Stabilität
der Zellzustände oder sprachliche Leistung. Der
[zugehörige Versuch](https://github.com/SirGator/Nerva-Token/blob/main/docs/benchmarks/dialog-writes.md)
prüft diese Trennung am eingefrorenen Dialoggraphen.

~~~sh
lake build NERVA Token
lake env lean -DwarningAsError=true src/NERVA/Dynamics/WriteLimit.lean
lake env lean -DwarningAsError=true Token/Memory/WriteLimit.lean
~~~
