# Wie lange unterscheidet Epre die Impulsreihenfolge?

**Bei den unten angegebenen Zeitkonstanten liefern Abstände von 5, 10, 15,
20 und 25 ms entgegengesetzte Vorzeichen. Ab 30 ms ist die Evidenz auf
diesem 5-ms-Raster in beiden Reihenfolgen negativ.**
[Lean](CheckCenteredTiming.lean) beweist das für den Zeitpunkt des zweiten
Impulses eines einzelnen Paars aus Ruhe. Der spätere Gewichtsverlauf und ein
Abruf nach wiederholtem Training bleiben eigene Messungen.

## Einseitige Eingangsspur

Zur [zentrierten Regel](CenteredPlasticity.md) kommt ein lokaler Filter hinzu.
Bei Epre ersetzt $z_t=\rho z_{t-1}+x_t$ den Eingang $x_t$ vor der Zentrierung.
Filter, beide Mittel und Evidenz starten bei null. Wir verwenden je einen
positiven Impuls $X$ am Eingang und $U$ am Ziel. Für $X\le1$ und
$0\le\rho\le1$ bleibt die Begrenzung des Eingangs auf 1 wirkungslos.
Der Abstand zählt ab Ankunft am Kontakt. Zwischen den Impulsen liegen
$k$ leere Takte. Auch darin laufen Filter und Mittel weiter.

Seien $\beta,\gamma$ die Aktualisierungsanteile der Eingangs- und Zielmittel
und $\alpha$ der Anteil neuer Evidenz. Unmittelbar nach dem zweiten Impuls
gelten `forward_eq` und `backward_eq`.

$$
\begin{aligned}
L_0 &= \rho-\beta, &
L_{k+1}&=(1-\beta)L_k-(1-\rho)\rho^{k+1},\\
e_{X\to U} &= \alpha X U L_k, &
e_{U\to X} &=-\alpha X U\gamma (1-\gamma)^k.
\end{aligned}
$$

Für $\alpha>0$ und $0<\gamma<1$ sind die Vorzeichen genau dann
entgegengesetzt, wenn **$L_k>0$**. Beim Vorlauf muss der verbliebene
Eingang am zweiten Impuls sein bisheriges Mittel übersteigen. Für
$0\le\beta,\rho\le1$ kann diese Bedingung nach dem ersten Ausfall
bei längerem Abstand nie wieder eintreten (`no_recovery`).
Ohne Nachlauf ($\rho=0$) und bei gleichen Mittelraten stimmen die beiden
Werte exakt überein (`no_tail`). Verlagert man den Filter auf das Ziel,
vertauscht sich bei gleichen Raten und Impulsstärken die Präferenz (`exchange`).

Für eine direkte Rechnung liefert `lag_identity`

$$
(1-\beta-\rho)L_k=(1-\rho)\rho^{k+1}-\beta(1-\beta)^{k+1}.
$$

Beim Sonderfall $\rho=1-\beta$ gilt $L_k=(1-\beta)^k(1-(k+2)\beta)$
(`equal_decay`). Damit bleibt die Bedingung ohne Division durch null prüfbar.

## Vorhersage für den Einzelkontakt

Die Zeitkonstanten betragen 10 ms für die Eingangsspur, 200 ms für beide
Mittel und 20 ms für die Evidenz. Bei einem Takt von 5 ms folgt
$\rho=e^{-5/10}$, $\beta=\gamma=1-e^{-5/200}$ und $\alpha=1-e^{-5/20}$.
`clock_bounds` schließt die Exponentialwerte durch rationale Schranken ein.
`cutoff` prüft die Grenze für das ganze Rechteck
$0{,}606\le\rho\le0{,}607$ und $0{,}024\le\beta\le0{,}025$.
`five_ms` beweist damit den Vorzeichenwechsel für die konkreten Zeitkonstanten.
Die folgenden Zahlen sind gerundete Vorhersagen für $X=U=1$.

| Abstand | Leertakte | Eingang zuerst | Ziel zuerst |
|---:|---:|---:|---:|
| 5 ms | 0 | +0,128703 | −0,005461 |
| 15 ms | 2 | +0,038921 | −0,005195 |
| 25 ms | 4 | +0,006303 | −0,004942 |
| 30 ms | 5 | −0,000996 | −0,004820 |

Eine direkte Gegenprobe misst in getrennten Kopien die Spur unmittelbar
nach dem zweiten Impuls bei 25 und 30 ms. Gleiches Vorzeichen ab 30 ms
lässt noch verschiedene Beträge zu. Andere Anfangsmittel, frühere Impulse
oder eine kontinuierliche Zielspannung ändern die Voraussetzungen.

## Wann zählt die Synapse ihre eigene Wirkung mit?

In einem passiven Abschnitt mit additiven Eingängen und gemeinsamem
Abklingfaktor $\delta$ liefert der Abzug des ganzen Eigenbeitrags exakt
die Spannung des übrigen Eingangs (`subtract_history`, `corrected_evidence`).
Ist dieser Eingang null, bleibt die Evidenz aus Ruhe null. Für nichtnegative
Beiträge zeigt `passive_reset_step` zudem, dass $c'=\min(c^*,V)$ den eigenen
Anteil $c^*$ bei einem Reset auf null löscht und ihn sonst erhält. Dabei ist
$V$ die Spannung nach der Entscheidung über den Reset.

Sei $A$ der Spannungsbeitrag der Ankunft und $X$ ihr Wert für die Eingangsspur.
Zieht man nur die aktuelle Ankunft ab, bleibt nach einem
Takt $\delta A$ übrig. Ohne jeden weiteren Reiz ergibt sich dann bereits
$e_2=\alpha X\delta A(\rho-\beta)$ (`immediate_self_bias`). Bei positivem
Rest und $\rho>\beta$ entsteht also positive Evidenz ohne fremden Zielreiz.
Die Zerlegung setzt einen linearen passiven Verlauf zwischen Resets voraus.
Eine nachträgliche Begrenzung der korrigierten Spannung kann ihren Wert ändern.
Sie rekonstruiert keine alternative Spikefolge im rückgekoppelten Netz.

## Prüfung

Mit Lean 4.36.0, lokal gebautem Mathlib und dem Modul
[`Research.Perception.SensoryAdaptation`](../lean/Research/Perception/SensoryAdaptation.lean)
im `LEAN_PATH` genügt folgender Aufruf.

```sh
lean -DwarningAsError=true research/validation/CheckCenteredTiming.lean
```
