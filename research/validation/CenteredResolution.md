# Was ändert sich beim Wechsel von 50 auf 5 ms?

**Die Zehntelung der Lernrate gleicht die Zahl der Schritte nur näherungsweise aus.**
Bei konstanter Evidenz lässt sich der verbleibende Fehler eng begrenzen.
Bei wechselnden Signalen kann die feinere Abtastung sogar zwei entgegengesetzte
Lernrichtungen auflösen, die bei 50 ms beide unsichtbar bleiben.

Die [Lean-Beweise](CheckCenteredResolution.lean) betreffen einen Kontakt
der [zentrierten Regel](CenteredPlasticity.md) in exakter reeller Arithmetik.
Die folgenden Zahlen sind Rechenvorhersagen für vorgegebene Messreihen.

## 1. Was leistet die Skalierung der Lernrate?

Ein Schritt $w'=w+q(T-w)$ schließt den Anteil $q=\eta M|e|$ des Abstands
zum Ziel $T$. Bei der Regel E ist $T$ je nach Richtung null oder die obere
Gewichtsgrenze $W$. Bleiben Ziel und Schrittanteil konstant, ergibt sich
nach $n$ Schritten das Gesamtmaß $Q_n$ (`held`, `nominal`, `strict`).

$$
w_n=w_0+Q_n(T-w_0),\qquad Q_n=1-(1-q)^n,\qquad
0\le nq-Q_n\le\frac{n(n-1)}2q^2\quad(0\le q\le1).
$$

Für $n\ge2$ und $q>0$ ist die Differenz strikt positiv. Jeder weitere
Schritt wirkt auf den schon verkleinerten Abstand. Mit $r=M|e|\in[0,1]$,
$\eta_{50}=0{,}01$ und $\eta_5=0{,}001$ folgt für ein 50-ms-Fenster

$$
0\le 0{,}01r - \left[1-(1-0{,}001r)^{10}\right]\le 0{,}000045r^2.
$$

Bei $r=1$ ergeben die zehn Schritte zusammen etwa 0,00995512 des anfänglichen
Abstands. Das sind rund 0,449 % weniger als der einzelne grobe Schritt
(`ten`, `ten_full`). Für $W=2$ und $w_0,T\in[0,2]$ ist der absolute
Gewichtsunterschied unter diesen Annahmen höchstens 0,00009.

Ein exponentieller Filter mit Anteil $1-\exp(-h/\tau)$ verhält sich bei
**festgehaltenem Filtereingang** exakt gleich über zehn Schritte der Länge
$h$ und einen Schritt der Länge $10h$ (`exponential`). Bei der Evidenz ist
dieser Eingang das Produkt zweier Abweichungen von den bisherigen Mitteln.
Auch bei konstanten Rohwerten können die Mittel und damit das Produkt variieren.

## 2. Wie lässt sich eine Abweichung im Versuch prüfen?

Für die zehn feinen Schritte dürfen $q_i\in[0,0{,}001]$ und $T_i\in[0,W]$
beliebig wechseln. Zur Kontrolle alle Vorschläge zusätzlich mit dem
gemeinsamen **Anfangsgewicht** $w_0$ auswerten. Sei $w_f$ der Endwert nach
zehn tatsächlichen Änderungen und $w_g=w_0+Q(T-w_0)$ der grobe Endwert.
Dann gilt (`sequential_error`, `one_block`)

$$
\left|(w_f-w_g)-
\left[\sum_{i=0}^9 q_i(T_i-w_0)-Q(T-w_0)\right]\right|
\le 0{,}000045 W.
$$

Die Klammer erfasst, wie stark sich die gemessenen Vorschläge unterscheiden.
Der Rest beschreibt die zusätzliche Wirkung der schrittweisen Anwendung.
Die Schranke gilt pro Kontakt und Fenster bei gemeinsamem Anfangsgewicht.
Sie begrenzt weder die Klammer noch die spätere Abweichung zweier rückgekoppelter Netze.

## 3. Warum das Messfenster selbst zählt

Für Ecount gilt mit $f(N)=N/(1+N)$ und nichtnegativen Ankunftszahlen $N_i$
bereits vor der Zentrierung (`count_window`)

$$
\frac{1}{10}\sum_i f(N_i)\le f\left(\sum_i N_i\right)\le\sum_i f(N_i).
$$

Bei genau einer Ankunft sind der grobe Wert 0,5 und das Mittel der zehn
feinen Werte 0,05. Außerdem kann die Spannung am Fensterende die zeitliche
Zuordnung zur Ankunft verlieren.

**Konkrete Gegenprobe.** Ein erregender Kontakt beginnt mit Eingangsmittel
null, Zielmittel 0,5 und Evidenz null. Die Freigabe ist 1. In beiden Folgen
gibt es genau eine Ankunft im achten Teilfenster. Der normierte Zielwert
hat in beiden Fällen Mittel und Endwert 0,5.

| Teilfenster | Ankünfte | Zielwert A | Zielwert B | Evidenz A | Evidenz B |
|---|---:|---:|---:|---:|---:|
| 1 bis 7 | je 0 | 0,50 | 0,50 | 0 | 0 |
| 8 | 1 | 0,75 | 0,25 | +0,003086261 | −0,003086261 |
| 9 | 0 | 0,25 | 0,75 | +0,003017786 | −0,003017786 |
| 10 | 0 | 0,50 | 0,50 | +0,002943277 | −0,002943277 |

Beide Mittel verwenden $\beta=1-\exp(-5/2000)$, die Evidenz
$\alpha=1-\exp(-5/200)$. Die Tabelle rundet die mit `fine` berechneten
Werte. Für $0<w_0<W$ beweist `opposite` die Gewichtszunahme in A und
die Abnahme in B. Bei $w_0=1$, $W=2$ sind die Änderungen spiegelbildlich
und betragen etwa $\pm0{,}0000090473$ (`mirror`).

Bei 50 ms ist die Zielabweichung in beiden Fällen null. Das Gewicht bleibt
exakt unverändert, auch wenn man für den Eingang ein anderes Aggregat wählt
(`coarse`). Ob solche Verläufe im regulären Sensory-Modell auftreten, ist
an den tatsächlichen Ankünften und Spannungen zu prüfen. Rückkopplung,
veränderte Spikezeiten und Gleitkommarundung liegen außerhalb dieses Beispiels.

## Prüfung

Mit Lean 4.36.0, lokalem Mathlib und dem Modul
[`Research.Perception.SensoryAdaptation`](../lean/Research/Perception/SensoryAdaptation.lean)
im `LEAN_PATH` genügt

```sh
lean -DwarningAsError=true research/validation/CheckCenteredResolution.lean
```
