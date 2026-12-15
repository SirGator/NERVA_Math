# Allometrie · Abgleich aller Sätze aus LR-0076

[Bericht](../investigations/LR-0076.md) · [Lean-Import](../lean/Research/Allometry.lean) ·
[Zahlenprüfungen](CheckAllometry.lean) · [Wissenskarte](../KNOWLEDGE_MAP.md)

Alle folgenden Sätze liegen unter `Research.Allometry`. Die räumliche
Pilotserie in `NERVA_Modell/research/spatial_scaling` prüft ausgewählte
Modellfolgen. Die Beziehungen zwischen Regionen sind externe
Vergleichsmodelle. Es wurden weder biologische Exponenten geschätzt noch
Beziehungen als Signale an Neuronen übertragen.

## [Geometry](../lean/Research/Allometry/Geometry.lean) · Raum und Laufzeit

| Sätze | Bedingung und Folgerung | Messung und Grenze |
|---|---|---|
| `density_ratio`, `same_density_iff` | Bei Anfangsmasse N > 0, Volumen V > 0 und isotroper Streckung c > 0 beträgt das Verhältnis der Dichten k/c³. Es ist genau eins für k = c³. | Zellen pro Volumeneinheit. Bei einachsiger Dehnung um c beträgt das Volumenverhältnis c. Lokale Inhomogenität bleibt offen. |
| `cubic_root`, `constant_density`, `fixed_volume` | Die positive Kubikwurzel des Massenfaktors k erhält als Längenfaktor die mittlere Dichte. Im festen Volumen steigt die Dichte um Faktor k. | Vergleich D und V. Natürliche Zellzahlen müssen vorgegeben oder gerundet werden. |
| `neighborhood_preserved`, `reaches_fixed_radius` | Bei gemeinsamer positiver Skalierung bleiben Paarabstände innerhalb des mitwachsenden Radius genau wie zuvor. Der feste Radius R entspricht dagegen ursprünglich R/c. | Längeneinheiten. Neue Zellen können alte Nachbarn aus der Auswahl der nächsten d verdrängen. |
| `transit_sum`, `deadline`, `slower` | Bei h Kanten, Grundzeit b, Weglänge l > 0 und Geschwindigkeit v > 0 beträgt die ideale Laufzeit hb + cl/v. Sie wächst mit c und unterschreitet W genau für c < (W−hb)v/l. | µs und Länge/µs. Konstanter Weg ohne zusätzliche Wartezeit. Kürzere Alternativwege und andere Impulse können zuerst eintreffen. |
| `scaled_speed`, `rounded_transit` | Positive gemeinsame Skalierung von Länge und Geschwindigkeit erhält die aufgerundete Laufzeit. Einzelnes Aufrunden je Kante erhöht die Laufzeit eines nichtleeren Weges um mindestens null und weniger als h Zeiteinheiten. | Kontrolle speed. Exakte reelle Arithmetik. Eine vor der Rundung gerundete Gleitkommazahl kann nahe der Ganzzahlgrenze abweichen. |

## [Wiring](../lean/Research/Allometry/Wiring.lean) · Kontakte

| Sätze | Bedingung und Folgerung | Messung und Grenze |
|---|---|---|
| `exact_degree`, `edge_fraction` | Bei festem Eingangsgrad d gilt S = N·d. Für N > 1 folgt S/(N(N−1)) = d/(N−1). | S in Kontakten. Nur ohne Schleifen und Mehrfachkontakte ist der Quotient ein belegter Anteil zulässiger Paare. |
| `uniform_access`, `dilution`, `proportional_degree` | In r Versuchen mit zusammen r·d Kontakten und exakt gleicher Vertretung von n möglichen Quellen ist die mittlere Zahl aktiver Kontakte m·d/n. Bei festen positiven m,d sinkt sie mit n. Gemeinsames Skalieren von n,d erhält sie. | Modellansatz. Die arithmetische Identität setzt die Inzidenzbilanz voraus. Im Pilot wächst m mit N, die Auswahl ist räumlich verzerrt. Keine implizite Zufallsannahme. |
| `fewer_dense_targets` | Bei einem endlichen Kontaktbudget B haben höchstens B/h Ziele wenigstens h positive Kontaktinzidenzen für h > 0. Die Produktform gilt auch bei h = 0. | Zahl simultan versorgbarer Ziele bei gegebenen Kontakten. Die Stärke und das Timing der Kontakte fehlen. |

## [RegionalGrowth](../lean/Research/Allometry/RegionalGrowth.lean) · Regionale Massen

| Sätze | Bedingung und Folgerung | Messung und Grenze |
|---|---|---|
| `share_gain`, `unchanged_uniform` | Bei positiver lokaler Masse und positiven Gesamtsummen wächst der Anteil genau dann, wenn der lokale Wachstumsfaktor das massengewichtete Mittel übersteigt. Einheitliche positive Skalierung erhält alle Anteile. | Zellenäquivalente aus normierten Gewichten. Ein Feld kann absolut wachsen und relativ schrumpfen. Mit anfangs leerem Feld ist der Wachstumsfaktor undefiniert. |
| `relative_growth`, `faster_region` | Bei positiven Massen und gemeinsamem normiertem Parameter k > 0 ändert sich das Verhältnis um k^(x−y). Bei k > 1 und x > y steigt es. | Bedingtes Potenzmodell. Zwei Querschnitte identifizieren keinen allgemein gültigen Exponenten. |
| `compose_power` | Zwei normierte Potenzen mit Referenzwert eins verketten sich auf positiven Eingängen durch Multiplikation der Exponenten. | Dimensionslose Faktoren. Weitere Vorfaktoren erzeugen zusätzliche Terme. |

## [Relations](../lean/Research/Allometry/Relations.lean) · Optionale Referenzbedingungen

| Sätze | Bedingung und Folgerung | Messung und Grenze |
|---|---|---|
| `split_feasible` | Bei vorgegebener Gesamtmasse T sind zwei reelle Intervalle gemeinsam erfüllbar genau bei geordneten Einzelgrenzen und Summe der Minima ≤ T ≤ Summe der Maxima. | Externe Zulassungsprüfung. Ein Intervall [0,4 bis 0,6] kann eine kontinuierliche Lösung enthalten und jede ganze Zellzahl ausschließen. |
| `log_roundtrip`, `unique_if_nonunit`, `positive_fixed` | Für x,a,b > 0 hat x ↦ b(a·xᵘ)ᵛ im Logarithmus die Gestalt z ↦ c + qz mit c = log b + v log a und q = vu. Für q ≠ 1 ist exp(c/(1−q)) der einzige positive Fixpunkt. | Normierte Massen. Eine Lösung kann Budgets verletzen. Bei Null ist eine logarithmische Interpretation unzulässig. |
| `unit_consistency` | Bei q = 1 hat die affine Gleichung genau bei c = 0 einen Fixpunkt. | Widerspruchstest. Bei c = 0 ist jede Logmasse möglich und damit die Lösung mehrdeutig. |
| `iteration_converges`, `feasible_oscillation` | Unter der festen Iteration, gegebenem Fixpunkt und Betrag von q unter eins geht der absolute Fehler im Lograum gegen null. Bei q = −1 und c = 0 existiert der Fixpunkt null neben dem Zweierzyklus zwischen −1 und 1. | Formales Gegenbeispiel zur hinreichenden Wirkung von Lösbarkeit. Kein Satz über synaptische Entwicklung oder numerisch gerundete Regler. |
