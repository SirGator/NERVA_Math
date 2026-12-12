# I02 – Was zeigt die Erholung nach einer Wiederholung?

[Geprüfte Lean-Sätze](../validation/CheckHabituationContrast.lean) · Versuchsplanung und synthetische Gegenbeispiele

## Vier Messungen je Lücke

XX steht für wiederholte Darbietung von X, gefolgt von der Probe X. XY bezeichnet dieselbe Vorgeschichte mit Probe Y. Gezählt werden die Impulse im gleich langen Probenfenster derselben Zellgruppe. Alle vier Bedingungen starten je Paar aus demselben gespeicherten Zustand einschließlich Zufallszustand. Die Lücke enthält ein oder neun neutrale Fenster.

Der Zähler **S = XY + YX − XX − YY** addiert die beiden Unterschiede bei gleicher Probe, nämlich YX − XX und XY − YY. Positive Summen können einseitig entstehen. Daher beide Einzelwerte zeigen. Jeder rein additive Beitrag der Vorgeschichte, der Probe oder einer gemeinsamen Ermüdung fällt heraus. Umgekehrt lässt sich jede Tabelle mit S = 0 als Summe aus Zeilen- und Spalteneffekten darstellen (`zero_iff_additive`). Verschiedene Mechanismen können sich dabei gegenseitig aufheben.

## Erholung und lokales chemisches Feld

Die Erholung ist R = S(1) − S(9). Für einen kontrollierten Vergleich nur das Feld ab Beginn der Exposition umschalten. Den zusätzlichen Kontrast E(g) = S_an(g) − S_aus(g) und die Differenz R_an − R_aus = E(1) − E(9) ausweisen. Ein positiver Wert kann auch bei Vorzeichenwechsel entstehen.

Ein ideales Modell senkt mit aktivem Feld ausschließlich die Wiederholungsantworten zusätzlich um a_X qᵍ bzw. a_Y qᵍ. Additive Nebenwirkungen sind zulässig. Die nichtnegativen Amplituden gelten unmittelbar nach Exposition. Pro neutralem Fenster bleibt derselbe Anteil q zwischen 0 und 1 erhalten. Damit gilt E(9) = q⁸ E(1). Bei E(1) > 0 wird ein vorab festgelegter Erholungsanteil η ohne Vorzeichenwechsel genau dann erreicht, wenn **q⁸ ≤ 1 − η** (`strong_iff`). Beispielhaft erfordert mindestens die halbe Erholung q⁸ ≤ ½. Zwei Lücken allein bestätigen das Abklinggesetz nicht.

## Gegenprobe ohne Erkennung der Wiederholung

| Synthetische Messung | XX | XY | YX | YY | S |
|---|---:|---:|---:|---:|---:|
| Feld aus oder lange Lücke | 20 | 6 | 20 | 6 | 0 |
| Kurz, nach X beide Antworten halbiert | 10 | 3 | 20 | 6 | 7 |
| Kurz, zusätzlich nach X fünf Impulse Grundaktivität | 15 | 8 | 20 | 6 | 7 |

Eine gemeinsame Dämpfung nach X kann schon vollständige Erholung vortäuschen. Reine Multiplikation lässt bei nichtnegativen Probenstärken höchstens eine der beiden Einzeldifferenzen positiv werden (`scaling_excludes_both`). Mit zusätzlicher Grundaktivität sind sogar beide positiv, hier +5 und +2. Die Feldkontrolle misst den Beitrag des Eingriffs. Zur Unterscheidung der Mechanismen zusätzlich die Grundaktivität vor der Probe und Antworten auf einen dritten, untrainierten Reiz prüfen.

Falls ein absoluter Messfehler von höchstens e pro Zelle unabhängig begründet ist, betragen die Fehlergrenzen für S, R und R_an − R_aus höchstens 4e, 8e und 16e. Für Streuung zwischen Zufallsstarts braucht es eine eigene Auswertung.

```bash
lake env lean -DwarningAsError=true research/validation/CheckHabituationContrast.lean
```
