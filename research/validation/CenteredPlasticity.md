# Welche zeitlichen Beziehungen erkennt die zentrierte Lernregel?

**Vorhersage für einen Einzelkontakt.** Gleichzeitige und versetzte positive
Einzelimpulse liefern beim letzten Impuls entgegengesetzte Vorzeichen.
Bei gleicher Glättung beider Mittel kann die Spur die beiden Reihenfolgen
gleich starker Impulse nicht unterscheiden. Ein um einen Schritt verspätetes
Lernsignal kann sogar die Richtung der Gewichtsänderung umkehren.

## Präzise Regel

[Die Beweise](CheckCenteredPlasticity.lean) verwenden die
[lokalen Mittel und Residuen](../lean/Research/Perception/SensoryAdaptation.lean)
des Sensormodells. Für jeden diskreten Schritt gelten

$$
\begin{aligned}
e' &= (1-\alpha)e+\alpha(x-\mu_x)(u-\mu_u),\\
\mu'_x &= (1-\beta_x)\mu_x+\beta_x x,\quad
\mu'_u = (1-\beta_u)\mu_u+\beta_u u,\\
q &= \eta M |e'|,\qquad
T = \begin{cases} W & p e'>0\\ 0 & p e'\le 0,\end{cases}\\
w' &= (1-q)w + qT.
\end{aligned}
$$

Beide Abweichungen verwenden die **alten** Mittel. Der Betrag $w$ ändert
sich mit der **neuen** Spur. Das Vorzeichen $p\in\{+1,-1\}$ bleibt fest.
$M$ moduliert ausschließlich die Änderung des Betrags.

## Grenzen und Erhalt

* Für Eingänge, Startmittel, Glättungsraten und $\eta M$ in $[0,1]$,
  $|e_0|\le1$ und $0\le w_0\le W$ bleiben $|e|\le1$, $0\le q\le1$ und
  $0\le w\le W$ über beliebig viele Schritte erhalten. Bei anderen
  Eingangsbereichen genügt für den Betrag die direkte Bedingung
  $q\in[0,1]$. Bei $q>1$ kann der Betrag das Ziel überschreiten.
* Für $q=0$ bleibt der Betrag erhalten. Für $q>0$ und $0<w<W$ steigt
  er bei $p e'>0$ und sinkt beim entgegengesetzten Vorzeichen. Zwei
  gegensinnig gepolte Kontakte mit derselben Spur und komplementären
  Startbeträgen haben weiter Summe $W$.
* Zwei Startbeträge bei **identischer** Folge von Spuren, Modulation und
  Polarität behalten nach $n$ Schritten genau den Anteil
  $\prod_{i=0}^{n-1}(1-q_i)$ ihrer Differenz. Ein Schritt mit $q=1$
  löscht diese Differenz vollständig. In einem rückgekoppelten Netz
  können sich schon die Eingangssignale unterscheiden.

Ist $x$ konstant und $\mu_{x,0}=x$, gilt $e_n=(1-\alpha)^n e_0$ auch
für wechselndes $u$. Ein vorhandenes $e_0$ kann somit weiterhin Änderungen
auslösen. Bei gleicher Rate aller drei Mittel, $r=1-\alpha$ und konstanten
$x,u$ beweist Lean für beliebige Startwerte

$$
e_{n+1}=r^{n+1}e_0+r^n(1-r^{n+1})(x-\mu_{x,0})(u-\mu_{u,0}).
$$

Ein Start fern der Mittel erzeugt also vorübergehend Evidenz. Dieselbe
gemeinsame Rate liefert exakt $\mu_{xu}-\mu_x\mu_u=(1-\alpha)e$, sofern
das exponentielle Mittel des Produkts entsprechend initialisiert wird.
Die [frühere Kovarianz über die gesamte Stichprobe](CheckDendriticCovariance.lean)
ist unter Permutationen invariant. Die hier gewichteten Mittel hängen
von der zeitlichen Folge ab.

## Kontrollversuch zur Verzögerung

Startmittel und Spur seien null. Bei gemeinsamen Einzelimpulsen $X,U>0$
ergibt sich sofort $e'=\alpha XU$. Kommt zuerst $X$, folgen $k$ leere
Schritte und dann $U$, gilt mit $A=\alpha\beta_x(1-\beta_x)^k XU$

$$
e_{k+2}=-A,\qquad
e_{k+3}=A\big((1-\beta_x)\beta_u-(1-\alpha)\big)
$$

für einen anschließenden leeren Schritt. Bei umgekehrter Reihenfolge
vertauschen sich die Mittelraten. Für $A>0$ dreht sich das Vorzeichen
im leeren Schritt genau dann, wenn $(1-\beta_x)\beta_u>1-\alpha$.
Beide Abweichungen sind dort negativ und ihr Produkt positiv.

**Reproduzierbare Sollwerte** für $X=U=W=1$, $w_0=\eta=1/2$,
$\beta_x=\beta_u=1/2$. In beiden Kopien liegt $X$ im ersten, $U$ im
zweiten Schritt. Der dritte bleibt leer. $M=1$ genau einmal, sonst null.

| $\alpha$ | Lernsignal im Schritt | Spur beim Lernsignal | Endbetrag $p=+1$ | Endbetrag $p=-1$ |
|---|---:|---:|---:|---:|
| $7/8$ | 2 | $-7/16$ | $25/64$ | $39/64$ |
| $7/8$ | 3 | $7/128$ | $263/512$ | $249/512$ |

Die Zahlen sind in Lean bewiesene Vorhersagen für vorgegebene lokale Signale.
Bei einem Versuch die tatsächlichen $x,u$ vor der Zentrierung mitprotokollieren.
Eine Vorfilterung oder eine nur bei Ankünften aktualisierte Uhr kann den
leeren Schritt verändern oder ganz auslassen. Ob die Änderung dem Verhalten
[nützt](InhibitoryUtility.md), erfordert eine getrennte Prüfung auf Kopien.

## Prüfung

```sh
lake build Research.Perception.SensoryAdaptation
lake env lean -DwarningAsError=true research/validation/CheckCenteredPlasticity.lean
```

## Hintergrundaktivität und die Mitte des Gewichtsintervalls

Die erste Beobachtung in den Sensory-Kopien war ein Anstieg der Sehgewichte
bei D und E. Daraus entstand eine zusätzliche Frage. Können sich die
Gewichte auch unter symmetrischem Rauschen systematisch verschieben?

Die bewiesene Identität `drift_split` gilt für jeden Schritt und beide
Polaritäten $p=\pm1$. Sie benötigt keine Unabhängigkeitsannahme.

$$
\Delta w =
\underbrace{\eta M\, W p e'/2}_{\text{vorzeichenabhängiger Beitrag}}
+\underbrace{\eta M\, |e'|\,(W/2-w)}_{\text{Beitrag der Gewichtsgrenzen}}.
$$

Bei einem Paar von Messungen aus demselben Zustand mit demselben $M$
und den Werten $e'$ und $-e'$ hebt sich nur der erste Beitrag auf
(`mirrored_inputs`). Bei bedingt symmetrischen Vorzeichen mit festem
Betrag $q=\eta M|e'|$ wird der mittlere Abstand zur Mitte nach einem
Schritt mit $1-q$ multipliziert, wobei der Abstand hier vorzeichenbehaftet
gemeint ist. Zwei aufeinanderfolgende Messungen können bereits verschiedene
Zustände haben. Eine nur im Gesamtmittel symmetrische Verteilung garantiert
diesen Effekt unter Rückkopplung nicht. Der erste Beitrag kann auch bei
selbst ausgelöster Entladung oder einem gemeinsamen Reiz entstehen.

Eine mathematische Gegenprobe verwendet $s=\eta M p e'$ und
$w'=w+s\min(w,W-w)$. Für $|s|\le1$ bleibt sie beschränkt, und zwei
gespiegelte Proben aus demselben Zustand mitteln sich auf den Anfangswert
(`symmetric_bounds` und `symmetric_mirror`). Beide Intervallgrenzen sind
allerdings absorbierend (`symmetric_absorbing`). Gerade die in free01
beobachteten Nullgewichte könnten damit nicht aus eigener Kraft wieder
ansteigen. Das ist eine Einschränkung für die Regeneration. Diese Alternative
ist kein Bestandteil der acht vorab festgelegten Arme.

Die [zeitliche Erweiterung mit Eingangsspur](CenteredTiming.md) bestimmt die
Vorzeichengrenze für isolierte Paare und den Einfluss der eigenen Restspannung.
