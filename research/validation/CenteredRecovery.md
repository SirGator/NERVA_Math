# Wann kann ein Nullgewicht wieder wachsen?

**Ein exakt driftfreies, beschränktes Update hält beide Randwerte fest.**
Bei E kommt ein zweites Hindernis hinzu. Wenn ein Kontakt nur seine
empfangene Amplitude beobachtet, sieht er bei Gewicht null womöglich
keinen Ausschlag. Ein Zähler der Ankünfte kann dieses zweite Hindernis
überwinden. Die Grenzregel von Esym bleibt davon unberührt.

## Der unvermeidliche Preis der Erholung

Die [Lean-Beweise](CheckCenteredRecovery.lean) vergleichen zwei mögliche
Ausgänge $a,b\in[0,W]$ aus demselben lokalen Zustand bei Gewicht $w$.
Nur das Vorzeichen des Signals wechselt. Bei festem Betrag und
Wahrscheinlichkeit $p$ für den ersten Ausgang ist die bedingte Drift

$$
D=p(a-w)+(1-p)(b-w).
$$

Gilt $a-w\ge r$, dann $D\ge pr-(1-p)w$. Die Gegenbewegung kann höchstens
bis null reichen. Gilt umgekehrt $w-a\ge r$, folgt
$-D\ge pr-(1-p)(W-w)$ (`upward_cost`, `downward_cost`).
Daraus ergeben sich drei Konsequenzen.

* Bei $w=0$ und $p=1/2$ erzwingt eine Wiederbelebung um mindestens $r>0$
  die Drift $D\ge r/2$. Bei $w=W$ erzwingt eine Abnahme um $r$ entsprechend
  $D\le-r/2$. Beide Schranken sind scharf.
* Für jedes $0<p<1$ ist die Drift am jeweiligen Rand genau dann null,
  wenn beide Ausgänge dort bleiben (`absorbing`). Gilt diese Bedingung
  in jedem erreichbaren Randzustand, bleibt der Rand absorbierend.
* Bei gleich wahrscheinlichen Vorzeichen und $|D|\le\varepsilon$ gilt
  $\max(|a-w|,|b-w|)\le\min(w,W-w)+2\varepsilon$ (`near_boundary`).
  Mit $\varepsilon=0$ ist der bei [Esym](CenteredPlasticity.md) verfügbare
  symmetrische Spielraum also bereits maximal.

Gleiche Vorzeichenhäufigkeiten über einen ganzen Lauf garantieren keine
solche bedingte Symmetrie. Zwei aufeinanderfolgende Änderungen können
von verschiedenen Zuständen ausgehen.

## Gegenprobe mit begrenzter Freigabe

Ein Vorschlag für einen separaten Versuch verwendet die Schrittstärke
$q\in[0,1]$ und eine vorzeichenunabhängige lokale Freigabe $B\ge0$ in
Gewichtseinheiten. Beide Richtungen nutzen dieselbe vorgeschlagene Länge.

$$
h=q\min(w,W-w)+B,\qquad
a=w+\min(h,W-w),\qquad b=w-\min(h,w).
$$

Beide Ausgänge liegen im Intervall. Bei $B=0$ gilt die Esym-Regel.
Bei gleich wahrscheinlichen Vorzeichen ist $|D|\le B/2$. Für
$0\le B\le W$ wird die Grenze an beiden Rändern erreicht. Am unteren
Rand lauten die Ausgänge $B$ und null, am oberen $W$ und $W-B$
(`bounded`, `closed`, `balanced_bound`, `sharp`).

Bei ungleichen Wahrscheinlichkeiten gilt
$|D|\le B/2+|2p-1|h$ (`unequal_bound`). Für eine Folge bedingt
symmetrischer Schritte gilt $|\sum_t D_t|\le\sum_t B_t/2$
(`accumulated`). Einzelne realisierte Gewichtsverläufe können stärker
abweichen. Beispielhaft erlaubt $B=0{,}002$ bei $W=2$ einen Sprung von
null auf 0,002 und kostet dort im Mittel 0,001 pro freigegebenem Schritt.
Ohne verwertbares Signal sollte die Freigabe geschlossen bleiben.
Diese Alternative wurde hier ausschließlich mathematisch geprüft.

## Ein zweites Hindernis im Amplitudenkanal von E

Seien $m$ das bisherige Eingangsmittel, $e$ die Evidenz und $u$ die
Abweichung des Zielpotenzials von seinem bisherigen Mittel. Der Betrag
der eingetroffenen Signale sei $A=|w s|$ mit beliebigem zeitabhängigem
Faktor $s$. Dafür dürfen insbesondere keine früher mit anderem Gewicht
ausgesendeten Impulse eintreffen. E berechnet

$$
x=A/(1+A),\quad e'=(1-\alpha)e+\alpha(x-m)u,\quad
m'=m+\beta(x-m).
$$

Bei $(w,m,e)=(0,0,0)$ bleibt dieser Zustand für beliebig viele Schritte
erhalten (`zero_run`). Das gilt für jeden Verlauf von $u$, $s$ und
Lernfaktor. Die eigene Gewichtsschrittweite enthält $|e'|$. Eine
verbliebene Lernspur, ein abweichendes Eingangsmittel oder ein externer
Gewichtseingriff verändern die Voraussetzungen.

**Prüfbare Gegenprobe.** Auf einer Kopie die am Kontakt tatsächlich
gemeldeten Ankünfte zählen. Bei $N>0$ ergibt etwa $x=N/(1+N)>0$ auch
bei verschwindender Amplitude. Mit bisherigem Mittel null, positiver
Evidenzrate und positivem Lernfaktor wächst das Nullgewicht durch E
sofort, wenn $W>0$ und die Zielabweichung zur Polarität passt
($p_{\rm Syn}u>0$, `independent_input`). Initialisiert man hingegen das
Mittel mit genau dieser ersten Messung, ist $x-m=0$ und die Wirkung
bleibt zunächst aus (`matched_first`). Daher pro Kontakt Ankunftszahl,
Amplitude, altes Mittel und erste Gewichtsänderung getrennt prüfen.

## Prüfung

Mit lokalem Mathlib im `LEAN_PATH` und Lean 4.36.0

```sh
lean -DwarningAsError=true research/validation/CheckCenteredRecovery.lean
```
