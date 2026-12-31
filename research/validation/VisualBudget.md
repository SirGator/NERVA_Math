# Gleiche Gewichtssumme, andere Schwellenüberschreitungen

Im [eingefrorenen Empfänger A](https://github.com/SirGator/NERVA_Modell/blob/2d15f1e/research/observatory/INTRINSIC_PEER.md) nach 1.800 s erzeugten die 1.024 Sehgewichte
von B 7.227 Kernimpulse. Nach globaler Mittelung waren es null, nach
Mittelung je Zielzelle 6.556. Die [Lean-Rechnung](CheckVisualBudget.lean)
zeigt, wie ein solcher Unterschied schon bei **einem** Eingangsereignis
möglich ist. Sie bestimmt keine Schwellen des gemessenen Netzes.

## Hinreichende Bedingung

Jede von $n>0$ Zellen habe genau $d>0$ Kontakte. Ihre Gewichte $w_{ij}$
und gleichzeitigen Eingangsstärken $x_{ij}$ seien nichtnegativ.
$g_i>0$ ist der Abstand zur Schwelle unmittelbar vor dem Ereignis.
Ein Eingang von mindestens $g_i$ löst aus. Die Zellzustände und Eingänge
bleiben beim Vergleich gleich. Mit $S_i=\sum_j x_{ij}$, dem Zielmittel
$m_i=\sum_j w_{ij}/d$ und dem globalen Mittel $m=\sum_i m_i/n$ ergeben
sich die Eingänge $m_i S_i$ und $m S_i$. Beide Mittelungen erhalten
die Gewichtssumme (`same_budget`).

Wenn $S_i\le S$ und $g_i\ge D$ für alle Zellen, genügt
$m S<D$ für globale Stille. Gibt es zugleich eine Zelle $t$ mit
$m_t S_t\ge g_t$, feuert diese bei zielweiser Mittelung (`silent_vs_active`).

Bei vier Einheitsreizen und Schwellenabstand 1,5 genügt folgendes in
Lean durchgerechnetes Beispiel (`example_two_cells`). Die Gewichtssumme
beträgt jeweils 2.

| Ziel | ursprüngliche Gewichte | ursprünglicher Eingang | global gemittelt | am Ziel gemittelt |
|---|---|---:|---:|---:|
| 1 | 1 und 0,8 | 1,8 | 1 | 1,8 |
| 2 | 0,1 und 0,1 | 0,2 | 1 | 0,2 |

## Was geht innerhalb einer Zielzelle verloren?

Für jede Zelle und jedes Vergleichsniveau $c$ gilt (`centered_error`)

$$
\sum_j w_{ij} x_{ij} - m_i S_i
= \sum_j (w_{ij}-m_i)(x_{ij}-c).
$$

Gleiche Eingangsstärken an allen Kontakten einer Zelle erhalten ihren
Eingang exakt (`constant_input`). Bei ungleichen Stärken zählt, welche
Eingänge auf die stärkeren Kontakte treffen. Für $|w_{ij}-m_i|\le\varepsilon$
beträgt der absolute Fehler höchstens $\varepsilon S_i$. Ist
$|m_iS_i-g_i|>\varepsilon S_i$, bleibt die Schwellenentscheidung erhalten
(`drive_error`, `stable_threshold`).

Für einen empirischen Test wären die tatsächlichen zeitgleichen
Eingangsstärken und Schwellenabstände vor der ersten abweichenden
Entladung auszulesen. Schon danach können Rückkopplung, Reset und
Verzögerungen die verglichenen Zustände verändern. Auch ungleiche
Kontaktzahlen würden ein nach Kontaktzahl gewichtetes globales Mittel
erfordern.

Prüfung mit lokalem Mathlib im `LEAN_PATH` und Lean 4.36.0

```sh
lean -DwarningAsError=true research/validation/CheckVisualBudget.lean
```
