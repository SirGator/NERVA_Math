# Wann verändert das Blockieren eines Kontakts den ersten Spike?

**Bis zur ersten abweichenden Entladung lässt sich die Spannung der
blockierten Zielzelle aus der intakten Spannung und einer einzigen
vorzeichenbehafteten Spur rekonstruieren.** Das gilt für die unten
beschriebene passive Zelle bei gleichem Ablauf der Integrationen.

## Beobachtung und Reichweite

Der Versuch am regulären Modell umfasste E und Efine, zwei Starts und
je vier eingefrorene Fensteranfänge. Pro Kombination wurden bei jeder
Polarität zwölf Kontakte mit mittlerer und zwölf mit hoher eingetroffener
Signalstärke in den ersten 5 ms ausgewählt. Die folgende Auswertung
betrifft das **gesamte 50-ms-Fenster**.

| Blockierter Kontakt | Erste Spike-Abweichung | Keine Abweichung |
|---|---:|---:|
| Erregend | 329 / 384 | 55 / 384 |
| Hemmend | 304 / 384 | 80 / 384 |

Die passive Schätzung traf bei allen 633 Abweichungen Zeitpunkt, Ziel und
Richtung sowie bei 135 weiteren Blockaden das Ausbleiben einer Abweichung.
Der Abzug allein der momentanen Ankünfte traf 65 der 633 Abweichungen.
Die Zahlen sind Messwerte aus ausgewählten Kontakten. Die
[Lean-Beweise](CheckPassiveContribution.lean) erklären die Übereinstimmung
für eine einzelne Zielzelle unter expliziten Annahmen.

## Invariante über eine Folge von Integrationen

Beide Kopien starten mit identischer Spannung und Spur $c=0$. Für jeden
Zeitpunkt werden gleichzeitige Kontakte gemeinsam integriert. Sei $v$
die intakte Spannung nach dem vorigen Schritt, $u$ die blockierte und
$c=v-u$. Der passive Faktor $d$ kann je Schritt variieren, etwa
$d=\exp(-\Delta t/\tau)$. Der additive Term $g$ umfasst die gemeinsame
Entwicklung zwischen den Integrationen. Die übrigen Ankünfte summieren
sich zu $x$, die Ankünfte des geprüften Kontakts zu $a$. Die Maske $m$
ist in der Refraktärzeit null, sonst eins.

$$
z=dv+g+m(x+a),\qquad s=dc+ma,\qquad z-s=du+g+mx.
$$

Der letzte Ausdruck ist exakt die Spannung der blockierten Kopie vor
der Spikeentscheidung (`Batch.reconstruct`). In der Refraktärzeit
klingt die Spur weiter ab. Die Ankünfte entfallen und es gibt keinen Spike.
Bei zwei ausbleibenden Spikes wird $c'=s$. Bei zwei Spikes setzen beide
Kopien auf dieselbe Spannung zurück und $c'=0$ (`Batch.invariant`).

Bei gleicher Schwelle $\theta$ und außerhalb der Refraktärzeit gilt

| Richtung nach Blockade | Exakte Bedingung |
|---|---|
| Spike entfällt (−1) | $z-s<\theta\le z$ |
| Spike kommt hinzu (+1) | $z<\theta\le z-s$ |

Die Gleichheit an der Schwelle zählt als Spike. Für $d\ge0$ und feste
Polarität bleibt die Spur eines erregenden Kontakts nichtnegativ und die
eines hemmenden nichtpositiv. Daher kann die erste Abweichung im ersten
Fall nur ein entfallener, im zweiten nur ein zusätzlicher Spike sein
(`excitatory_first`, `inhibitory_first`).

Die Induktion über eine endliche, zeitlich geordnete Ereignisliste zeigt
für dasselbe Ziel die Gleichheit von physischem Vergleich und lokaler
Schätzung bis zum ersten Unterschied, einschließlich des Falls ohne
Unterschied (`first`, `fresh`). Die erste Abweichung kann lange nach
der entscheidenden Ankunft liegen. Bei Schwelle 1 hinterlässt ein Impuls
von $+0{,}4$ nach halbem Abklingen noch $+0{,}2$. Mit weiteren 0,9 feuert
nur die intakte Zelle. Bei $-0{,}4$ und weiteren 1,1 feuert nur die
blockierte Zelle. In beiden Fällen kommt im zweiten Schritt vom geprüften
Kontakt nichts an (`delayed_example`).

## Grenzen im Netz

* Die gemeinsame Ereignisliste muss alle relevanten Entscheidungszeitpunkte
  enthalten. Neu entstehende Eigenentladungen oder ausgelassene Integrationen
  können diese Bedingung verletzen. Im Netz müssen bis zur ersten Abweichung
  auch die anderen Zellen dieselben Spikeentscheidungen treffen.
* Ein entfallender hemmender Eingang kann bereits vor einer Spikeabweichung
  einen Rebound-Strom verändern. Dann unterscheidet sich $g$ zwischen den
  Kopien. Ebenso setzen unterschiedliche Schwellen, Refraktärentscheidungen
  oder wirksame Zeitkonstanten die Herleitung außer Kraft.
* Lean rechnet über reelle Zahlen. Ist der Spannungsfehler höchstens
  $\varepsilon$, reicht ein Schwellenabstand größer als $\varepsilon$
  für dieselbe Einzelentscheidung (`Batch.robust`). Die Rechnung gibt
  keine pauschale Fehlerschranke für Gleitkommazahlen.
* Nach der ersten Abweichung können Reset, neue Impulse und Rückkopplung
  auseinanderlaufen. Für spätere Entscheidungen oder den Nutzen einer
  Handlung liefert der Satz keine Vorhersage.

Prüfung mit lokalem Mathlib im `LEAN_PATH` und Lean 4.36.0

```sh
lean -DwarningAsError=true research/validation/CheckPassiveContribution.lean
```
