# E-22 · Funktionale Hemmung bei gleicher Ausgabeaktivität

[E-21](E-21-external-validation.md) ·
[Rust-Versuch](../../../NERVA/examples/functional_inhibition.rs)

Zwei binäre Hinweisquellen A und B sollen jeweils an einer
eigenen Ausgabezelle erkennbar sein. Beide Hinweise können
gleichzeitig aktiv sein. Die Erregung an A beträgt
`x_A + x_B/2 + b`, an B entsprechend
`x_B + x_A/2 + b`. Der gemeinsame Hintergrund `b`
ist entweder null oder 5/4. Die Schwelle liegt bei 1.
Die acht möglichen Eingangsmuster werden aus Ruhe geprüft.

Erregende Quellen und hemmende Relais laufen im nativen
Ereigniskern. Hemmung und Erregung erreichen die Ausgabe
in derselben Mikrosekunde. Die verzögerte Weiterleitung
über ein Relais erlaubt die feste zeitliche Zuordnung.
Die Auswertung betrachtet genau diesen Integrationszeitpunkt.

- **Ohne Hemmung:** Vergleich mit der ungefilterten Aktivität.
- **Gleichmäßige Hemmung:** Beide Ausgaben erhalten in jedem
  Versuch −1/2. Über alle acht gleich gewichteten Muster
  müssen insgesamt acht Ausgabeimpulse auftreten.
- **Gezielte Hemmung:** Ein Relais zieht den Hintergrund ab,
  die anderen ziehen an jeder Ausgabe den Beitrag des
  jeweils konkurrierenden Hinweises ab. Über alle acht
  Muster müssen ebenfalls acht Impulse entstehen. Die
  Impulsmenge muss in jedem Versuch exakt der aktiven
  Hinweisgruppe entsprechen.

Der Vergleich gleicht die Gesamtzahl der Ausgabeimpulse an.
Die interne Anzahl der Relaisimpulse ist keine Zielgröße.
Die Verschaltung und die Vorzeichen der Hemmwege sind im
Versuch vorgegeben.

Eine Zusatzprobe ändert ausschließlich die Hintergrundhemmung
um ±1/16. Da eine saubere aktive Ausgabe im Grundmodell
genau an der Schwelle liegt, soll stärkere Hintergrundhemmung
das Erkennen bei hohem Hintergrund verschlechtern. Die
geringere Hemmung soll die Codes in diesem Bereich erhalten.

## Messung

[Lean](../lean/Research/LocalDynamics/FunctionalInhibition.lean)
bestätigt die gleiche Gesamtzahl der Ausgabeimpulse, die
unterschiedlichen Trefferzahlen und die Grenze einer konstanten
Schwellenverschiebung für dieses Eingangsmodell.

| Variante | Exakt erkannte Muster | Ausgabeimpulse | Falsch ausgelöst | Fehlend |
| --- | ---: | ---: | ---: | ---: |
| Ohne Hemmung | 5/8 | 12 | 4 | 0 |
| Gleichmäßige Hemmung | 4/8 | 8 | 2 | 2 |
| Gezielte Hemmung | 8/8 | 8 | 0 | 0 |
| Gezielte Hemmung, Hintergrundhemmung −1/16 | 8/8 | 8 | 0 | 0 |
| Gezielte Hemmung, Hintergrundhemmung +1/16 | 5/8 | 4 | 0 | 4 |

Am Ausgang A ergibt ein aktiver A-Hinweis in Ruhe eine
ungefilterte Spannung von 1. Ein aktiver konkurrierender
B-Hinweis bei hohem Hintergrund ergibt 7/4. Eine konstante
Schwellenverschiebung kann den höheren Wert nicht unter
die Schwelle setzen und zugleich den niedrigeren passieren
lassen. Die gezielte Hemmung lässt die beiden verbleibenden
Spannungen dagegen genau den jeweiligen Hinweisen
entsprechen. In der Zusatzprobe zeigt sich die fehlende
Reserve oberhalb der Schwelle für aktive Hinweise.
Der Versuch prüft eine feste Funktion der Verschaltung.
Ihr Erwerb durch Plastizität und ihre Wirkung in größeren
rekurrenten Netzen bleiben offen.

Vom gemeinsamen Projektordner aus.

```bash
cargo run --offline --manifest-path NERVA/Cargo.toml --example functional_inhibition
python3 -B NERVA_Math/research/experiments/run_debian_continuity.py --native-evidence NERVA/target/debug/examples/functional_inhibition --output /tmp/nerva-e22
```
