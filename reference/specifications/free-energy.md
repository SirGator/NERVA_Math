# Endliche Free-Energy-Referenz

## Modell und Gültigkeit

Die Umgebung legt eine gemeinsame Wahrscheinlichkeitsmasse \(p(s,o)\) über
einem endlichen latenten Zustandsraum \(S\) und einem endlichen
Beobachtungsraum \(O\) fest. Alle Zellen sind nichtnegativ und summieren sich
zu eins. Für die ausgewertete Beobachtung \(o\) gilt
\(Z_o = \sum_s p(s,o) > 0\). Die Vergleichsverteilung \(q\) ist normiert
und darf nur dort positive Masse haben, wo \(p(s,o)>0\).

\[
F(q,o)=\sum_{s:q(s)>0} q(s)\log\frac{q(s)}{p(s,o)}.
\]

Beiträge mit \(q(s)=0\) sind null. Eingaben mit positiver Masse außerhalb des
Trägers erfordern eine erweiterte reelle Auswertung. Für die reelle Formel in
Lean dienen positive Evidenz und Trägerverträglichkeit als Voraussetzungen
der Prüfsätze. Das stellt sicher, dass deren mathematische Aussagen auch bei
Nullzellen gelten.

## Formale Prüfbedingungen

| Prüfbedingung | Satz |
|---|---|
| \(F(q,o)=D_{\mathrm{KL}}(q\Vert p(\cdot\mid o))-\log Z_o\) | `Reference.FreeEnergy.freeEnergy_eq_divergence_sub_log_evidence` |
| \(F(q,o)\ge-\log Z_o\), Gleichheit genau beim Posterior | `Reference.FreeEnergy.neg_log_evidence_le_freeEnergy`, `Reference.FreeEnergy.freeEnergy_eq_min_iff` |
| \(F(q,o)\le-\log\varepsilon\), wenn jede verwendete Zelle mindestens \(\varepsilon>0\) trägt | `Reference.FreeEnergy.freeEnergy_le_neg_log` |
| Monotone Abnahme bei Mischung mit demselben Posterior | `Reference.FreeEnergy.posteriorIterate_succ_le` |
| Geometrische Schranke der Energielücke und Konvergenz | `Reference.FreeEnergy.posteriorIterate_gap_le`, `Reference.FreeEnergy.posteriorIterate_tendsto_min` |
| Minimale Energie trotz konstanter Ausgabe | `Reference.FreeEnergy.constant_decoder_attains_minimum` |

## Anwendung auf ein neuronales System

1. Umwelt, Beobachtung, auszulesende Zustandsvariablen und Decoder vor dem
   Vergleich festlegen. Dieselbe Abbildung muss auf Zustände vor und nach
   dem Schritt sowie auf alle Kontrollläufe angewandt werden.
2. Zustände aus der unveränderten lokalen Dynamik erfassen. Der Decoder und
   die Energieberechnung laufen auf der Auswertungsebene. Die lernenden
   Zellen erhalten ihre Signale weiterhin aus lokalen Zuständen und Ereignissen.
3. Für eine Schrittbehauptung dieselbe Beobachtung \(o\) auf beiden Seiten
   auswerten. Bei einem Wechsel von \(o\) kann sich bereits der Evidenzterm
   ändern. Ein solcher Wechsel erfordert eine eigene Vergleichsbedingung.
4. Energiebefunde mit einem unabhängig geprüften Funktionstest verbinden.
   Bei Experimenten Decoderwahl und explorative Analyse auf Entwicklungsdaten
   vornehmen und das festgelegte Verfahren auf getrennten Validierungsdaten
   prüfen.

Die [Referenzdynamik](../reports/LR-0013.md) benutzt den bekannten Posterior als
analytische Vergleichsgröße. Der [Regelvergleich](../reports/LR-0014.md)
bewertet eine vorhandene lokale Gewichtsänderung mit einem festen Decoder.
Die Formel und Evidenzzerlegung orientieren sich an der variationalen Inferenz
und der mathematischen Darstellung des FEP. [Blei, Kucukelbir und McAuliffe](https://arxiv.org/abs/1601.00670) · [Buckley et al.](https://arxiv.org/abs/1705.09156)
