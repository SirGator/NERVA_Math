# E-11 · Erregung, Hemmung und Rückkehr eines Eigenimpulses

[Stufe 2](E-10-delayed-synapse.md) · [Versuchscode](relay_feedback.py)

## Drei Neuronen

A feuert bei einem Einheitsreiz. Seine plastische Synapse liefert B
den Beitrag `cₜ = (1/8 + 3w/4)xₜ`. B integriert mit Leckfaktor 1/4
und hat eine Ausleseschwelle von 3/8 ohne Reset. C beobachtet B. Es
feuert bei einem Potenzial ab 1/4, sofern es im vorigen Takt still war.
Sein Impuls erreicht B einen Takt später. Das Vorzeichen seiner
Verbindung legt die erregende oder hemmende Rolle fest. Der Betrag
bleibt 1/2. Mit dem von außen zugeführten Reiz `qₜ` gilt

```text
vₜ = vₜ₋₁/4 + cₜ + qₜ + r sₜ₋₁
sₜ = 1, wenn vₜ ≥ 1/4 und sₜ₋₁ = 0, sonst 0
yₜ₊₁ = vₜ₊₁ − vₜ/4 − cₜ₊₁ = qₜ₊₁ + r sₜ
r ∈ {−1/2, 0, 1/2}
```

Der Fall `r = 0` unterbricht ausschließlich den Weg von C nach B.
Die Lernregel sieht weiter dieselben Größen wie in E-10. Sie kann
den eigenen unmittelbaren Beitrag und seinen Membranrest abziehen.
Die beiden Terme im verbleibenden Messwert erscheinen an derselben
Stelle in der Gleichung.

## Vorab festgelegte Prüfungen

### Vorzeichen und Zeitfenster

Aus Ruhe erzeugt A genau einen Impuls. Das Gewicht bleibt bei 1/4.
Jeder Vergleich startet im gleichen Zustand. Die Auslese ist
aktiv, sobald B die Schwelle 3/8 erreicht.

- Ein äußerer Reiz der Stärke 1/4 im Folgetakt soll die Auslese bei
  erregendem Relais aktivieren. Bei unterbrochenem Weg bleibt sie
  unter der Schwelle.
- Ein äußerer Reiz der Stärke 1/2 im Folgetakt soll die Auslese bei
  hemmendem Relais unter der Schwelle halten. Bei unterbrochenem Weg
  soll er sie aktivieren. Derselbe Reiz einen Takt später soll trotz
  des hemmenden Relais die Auslese aktivieren.

Mit Startstärke 5/16 ergeben sich diese Vergleiche direkt aus den
Schwellen und der Übergangsgleichung. Die ein Takt lange Refraktärzeit
von C verhindert, dass die Rückkehr des ersten Relaisimpulses im
Folgetakt unmittelbar einen zweiten erzeugt.

### Lernen und Herkunft des beobachteten Signals

Pro Fenster folgt auf den Cue sieben Takte lang kein weiterer Cue.
Gewicht und Membranzustand werden über die Fenster hinweg fortgeführt.
Der Mittelwert umfasst sieben benachbarte Taktpaare. Für das
erste Paar mit aktivem Cue steht der Folgetakt als Messung zur
Verfügung. Das letzte Taktpaar über die Fenstergrenze hat wegen
fehlenden Cues Evidenz null und liegt außerhalb des Mittelwerts.

- Bei erregender Rückkopplung ohne äußeren Reiz und bei unterbrochenem
  Relais mit äußerem Reiz 1/2 im Folgetakt sollen die lokalen
  Beobachtungen und die Gewichtsfolge in allen Fenstern übereinstimmen.
  Das Gewicht soll aus 1/4 bis auf 0,001 an 1/2 heranlaufen.
- Wird der erregende Weg bei fortgesetztem Zustand nach diesem
  Training unterbrochen und gibt es weiterhin keinen äußeren Reiz,
  soll das Gewicht bis auf 0,001 an die Untergrenze heranlaufen.

Für die Vergleichsläufe gelten je 8192 Fenster und die Lernrate 1/4.
Bei der Unterbrechung hat jeder Fensterwechsel den Faktor
`1 − (1/4)(2/7)(1/8 + 3w/4)²` für das Restgewicht. Er liegt höchstens
bei 895/896. Damit reichen 8192 Fenster selbst ab Gewicht 1.
Bei erregender Rückkopplung oder passendem äußeren Reiz folgt die
Annäherung an 1/2 aus derselben Rechnung wie in E-10, skaliert auf
einen aktiven Beitrag unter sieben Taktpaaren. Der kleinste
Kontraktionsanteil ist 3/896. Bei Startgewicht 1/4 bleibt der
Cue stark genug für das Relais. Nach dem Relaisimpuls im Folgetakt
ist B im zweiten Folgetakt unter der Relaisschwelle. Im restlichen
Reizfenster fällt das Potenzial weiter.

## Lean und Messung

[Lean-Modul](../lean/Research/LocalDynamics/RelayFeedback.lean).
`observation_eq_drive` beweist, dass der Restwert äußeren Eingang und
Rücklauf addiert. `replay_trace` beweist für jede endliche Folge fester
Kontaktbeiträge, dass sich bei unterbrochenem Rückweg dieselbe
Zustandsspur durch Einspeisen der aufgezeichneten Rücklaufamplituden
erzeugen lässt. Im Versuch läuft das Gewicht in beiden Schaltungen
mit. Die Simulation prüft die Gleichheit der lokalen Messungen und
Gewichte in jedem Fenster.

`experimental_potential_bound` erhält die Schranke `|v| ≤ 5/2`
bei Leck 1/4, `|c| ≤ 7/8`, `|q| ≤ 1/2` und `|r| ≤ 1/2`.
Die Schranke gilt taktweise und somit über beliebig viele Takte,
solange diese Voraussetzungen gelten. Sie lässt dauerhaftes
Auftreten von Impulsen zu. `echo_controls`, `excitation_enables` und
`inhibition_timing` prüfen die konkreten Vorzeichen und Schwellen.

Aufruf aus `NERVA_Math` über `python3 -B research/experiments/relay_feedback.py`.

| Reiz bei eingefrorenem Gewicht | Rückweg | Potenzial bei Reiz | Auslese |
| --- | --- | ---: | --- |
| Schwacher Reiz im ersten Folgetakt | getrennt | 0,328125 | aus |
| Schwacher Reiz im ersten Folgetakt | erregend | 0,828125 | an |
| Reiz im ersten Folgetakt | getrennt | 0,578125 | an |
| Reiz im ersten Folgetakt | hemmend | 0,078125 | aus |
| Gleich starker Reiz einen Takt später | hemmend | 0,394531 | an |

Mit Rücklauf allein und mit passendem äußerem Reiz allein stieg
`w` jeweils auf 0,500000000, bei identischen Zahlenwerten der lokalen
Signale in allen 8192 Fenstern. Nach Trennung des Rückwegs im
weiterlaufenden Modell ohne äußeren Reiz sank es auf 0,000006268.
Die lokale Regel benötigt für eine Herkunftsunterscheidung daher
zusätzliche Information, etwa eine Intervention oder den getrennt
beobachteten Rücklauf. Die Trennung des Rückwegs ist hier ein
kontrollierter Eingriff. Das Modell bestimmt den zu trennenden
Kontakt nicht selbst.

## Bezug zu NERVA

Der [Rust-Kern](../../../NERVA/src/core/dynamics.rs) hält hemmende
Anteile für einen optionalen Rebound getrennt. Das reduzierte
Experiment nutzt dafür keinen Rebound. C vermittelt eine explizite
Rückkopplung mit bekanntem Vorzeichen.
[H220](../../../NERVA_Modell/research/intrinsic/H220-results.md)
verglich die normale, getrennte und zeitversetzte Hemmung. Die
bekannten Aufgaben gelangen vollständig in 8/8, 0/8 beziehungsweise
1/8 Fällen. [H221](../../../NERVA_Modell/research/intrinsic/H221-results.md)
und [H222](../../../NERVA_Modell/research/intrinsic/H222-results.md)
unterscheiden Freigabe durch den Wegfall der Hemmung von zusätzlicher
Erregung. Siebzehn lokale Tests der archivierten Prüflogik zu H212
und H220 bis H222 bestanden anhand ihrer Testfälle. Diese Prüfung
enthält keinen neuen Debian-Lauf.
