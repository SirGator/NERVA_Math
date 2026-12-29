# Welche Aussage erlaubt ein Gradient bei einem Tokenwechsel?

Der [Zifferntausch in NERVA Token](https://github.com/SirGator/Nerva-Token/blob/main/docs/benchmarks/german-swap.md)
ändert die Reihenfolge zweier Ziffern in einem Text. Die richtige
nächste Ziffer hängt von dieser Reihenfolge ab. Wir betrachten eine
Interpolation der Eingabeströme vom ersten Text bei t = 0 zum
zweiten bei t = 1. Bei der Erzeugung werden weiterhin einzelne
direkte Eingabeports angeregt. Die Interpolation ist eine
mathematische Hilfskonstruktion.

## Die vollständige Änderung

Sei f(t) der Verlust zum Ziel des ersten Texts und g(t) der Verlust
zum anderen Ziel. Beide verwenden den gleichen Ausgabezustand bei t.
Mit den Ziellogits x, y und dem Logarithmus der Normierung z gilt
f = z − x und g = z − y. Die mittlere Änderung bei beiden Wechseln
ist damit

\[
 D=\frac{f(1)-f(0)+g(0)-g(1)}{2}
   =\frac{x(0)-y(0)+y(1)-x(1)}{2}.
\]

[`margins`](../Token/Memory/PairedSensitivity.lean) zeigt, dass sich
beide Normierungsterme exakt aufheben. D kann positiv sein, obwohl
eine dritte Ziffer in beiden Fällen die wahrscheinlichste ist.

## Wann liefert die lokale Ableitung eine gute Näherung?

Der Gradientenschätzer lautet L = (f′(0) − g′(1))/2. Das Minuszeichen
berücksichtigt den Rückweg. Angenommen, beide Verluste sind stetig
und haben die angegebenen Ableitungen auf dem Intervall. Wenn
|f′(t) − f′(0)| ≤ a und |g′(t) − g′(1)| ≤ b im Inneren gelten,
dann folgt aus dem Mittelwertsatz |D − L| ≤ (a + b)/2.
[`error_bound`](../Token/Memory/PairedSensitivity.lean) beweist
diese Schranke. Die diskreten lokalen Freigaben können bei einer
Interpolation umspringen. Die Voraussetzungen sind für die realen
Trajektorien damit offen.

## Glattes Gegenbeispiel

Für einen beliebigen gewünschten Schätzwert k wählen wir zwei
Logits x(t) = sin(−2 k t (1 − t) (1 − 2 t)) und y(t) = 0.
Beide sind betragsmäßig durch eins beschränkt. An beiden Enden
haben die zwei Klassen die Wahrscheinlichkeit 1/2. Trotzdem gelten
f′(0) = k und g′(1) = −k. Damit ist L = k und D = 0.
[`bounded` und `arbitrary_estimate`](../Token/Memory/PairedSensitivity.lean)
beweisen die Aussagen für echte Softmax-Verluste über den reellen
Zahlen. Das Beispiel begrenzt die Aussagekraft des Messverfahrens.
Ob ein trainierter Graph diese Kurve realisiert, ist eine eigene Frage.

~~~sh
lake env lean -DwarningAsError=true Token/Memory/PairedSensitivity.lean
lake build NERVA Token
~~~
