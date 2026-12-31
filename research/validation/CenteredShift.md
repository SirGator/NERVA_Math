# Was muss die zyklische Zeitkontrolle bei Ecount ergeben?

**Über alle 1.000 Verschiebungen ist die mittlere signierte Evidenz in
jedem Schritt exakt die Eingangsspur mal dem Stichprobenmittel des
zentrierten Zielsignals.** Dieses Mittel kann von null abweichen. Selbst
ein Mittel von null garantiert keine Erhaltung der Gewichte.

## Vorhersage für einen festen Verlauf

Die [Lean-Beweise](CheckCenteredShift.lean) verwenden die bereits
zentrierten Eingänge $a_t$ und Zielspannungen $b_t$ eines Kontakts.
Alle Kopien starten mit Evidenz null. Nur die Indizes des Zielsignals
laufen zyklisch. Für $n>0$ und $k=0,\ldots,n-1$ gilt

$$
e^{(k)}_{t+1}=(1-\alpha)e^{(k)}_t+\alpha a_t b_{(t+k)\bmod n}.
$$

Sei $A_0=0$ und $A_{t+1}=(1-\alpha)A_t+\alpha a_t$. Bei festem $t$
durchläuft der Zielindex jede Position genau einmal. Die lineare
Aktualisierung vertauscht daher mit der Mittelung über $k$
(`permutation`, `mean_evidence`, `constant_target`).

$$
\bar b=\frac{1}{n}\sum_{j=0}^{n-1}b_j,\qquad
\frac{1}{n}\sum_{k=0}^{n-1} e^{(k)}_t=\bar b A_t.
$$

Die **unverschobene Kopie zählt mit**. Für die anderen 999 Kopien
lautet das Mittel $(1000\bar b A_t-e^{(0)}_t)/999$ (`excluding_zero`).
Für eine Auswertung über alle 1.000 Kopien und $T$ Schritte ergibt
sich bei $\alpha>0$ aus `mean_total`

$$
\frac{1}{n}\sum_k\sum_{t=0}^{T-1}e^{(k)}_{t+1}
=\bar b\left(\sum_{t=0}^{T-1}a_t-\frac{1-\alpha}{\alpha}A_T\right).
$$

Der letzte Term berücksichtigt, dass die Spur am Ende des Ausschnitts
noch nicht abgeklungen sein muss. Auch für feste, in allen Kopien gleiche
Zeitgewichte gilt die punktweise Vorhersage unter der Summe (`weighted`).

## Weshalb lokale Zentrierung einen Rest lässt

Sei $b_t=y_t-m_t$ mit dem **alten** lokalen Mittel und
$m_{t+1}=m_t+\gamma b_t$. Bei konstanter Rate gilt
$n\gamma\bar b=m_n-m_0$ (`residual_mean`). Aus Anfangsmittel null
und zwei Messungen $(0,1)$ werden die Abweichungen $(0,1)$.
Mit denselben Eingängen und $\alpha=1/2$ beträgt das Evidenzmittel
nach dem zweiten Schritt $1/4$ (`nonzero_example`).

## Gewichte über die Verschiebungen

Eine feste Kontaktpolarität kann in $a_t$ eingehen. Sei $e_k$ die so
gerichtete neue Evidenz, $w_k$ das bisherige Gewicht der Kopie,
$W$ die Obergrenze und $g$ der gemeinsame Lernfaktor. Für die
[Regel E](CenteredPlasticity.md) gilt in diesem Schritt (`mean_increment`)

$$
\overline{\Delta w}
=g\frac W2\bar e+\overline{g|e_k|(W/2-w_k)}.
$$

Das bisherige Gewicht gehört **in** den zweiten Mittelwert, weil frühere
Schritte es je nach Verschiebung unterschiedlich verändert haben können.
Außerdem gilt $|\bar e|\le\overline{|e_k|}$ (`magnitude_bound`).

Ein [bewiesenes Beispiel](CheckCenteredShift.lean) mit zwei Verschiebungen
verwendet $a=(0,1)$ und $b=(1/2,-1/2)$. Letzteres entsteht aus den
Zielwerten $(1,1/4)$ mit Anfangsmittel und Mittelrate jeweils $1/2$.
Bei $\alpha=1/2$ bleibt die mittlere Evidenz in jedem Takt null.
Am Ende stehen $-1/4$ und $+1/4$. Bei $W=1$, $g=1/2$ und Startgewicht
$1/4$ steigt das mittlere Gewicht um $1/32$ (`drift_example`).

Für die Gegenprobe genügen $\bar b$ und ein einziger Durchlauf der Spur
$A_t$ je Eingang. Eine Abweichung vom Sollwert kann durch Rundung entstehen.
Wer die Zielmittel nach jeder Verschiebung neu bildet oder die Eingänge
über veränderte Gewichte rückkoppelt, prüft andere Voraussetzungen.
Die Verschiebungen teilen denselben Verlauf und sind keine unabhängigen
Netzstarts.

## Prüfung

Mit Lean 4.36.0, lokalem Mathlib und dem gebauten Modul
[`Research.Perception.SensoryAdaptation`](../lean/Research/Perception/SensoryAdaptation.lean)
im `LEAN_PATH` genügt

```sh
lean -DwarningAsError=true research/validation/CheckCenteredShift.lean
```
