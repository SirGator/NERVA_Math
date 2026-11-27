# Experimente

Ein Experiment prüft eine **formale Aussage** an der Implementierung. Es ist
das Gegenstück zur Lean-Arbeit und der Ort, an dem die Übertragbarkeit von
Ergebnissen auf NERVA tatsächlich entschieden wird (SPEC §12).

## Grundregeln

1. **Kein Experiment ohne formale Aussage.** Jedes Experiment beginnt mit einem
   Verweis auf einen Lean-Satz (`../proofs/`). Ein Experiment, das keine
   Aussage prüft, ist ein Tuning-Vorgang und gehört nicht hierher.
2. **Keine Parameteroptimierung ohne Begründung.** Die Parameter eines
   Experiments werden entweder aus der formalen Aussage übernommen oder aus
   einem anderen, benannten Grund gewählt (SPEC §8).
3. **Erfolgskriterien vorab festlegen.** Das Kriterium wird vor der Messung
   formuliert und nicht an das beobachtete Ergebnis angepaßt (SPEC §8).
4. **Der Meilenstein ist der Auftrag.** Solange kein Rust-Experiment zu
   `Research.Tam.milestone_two_association` / `soft_milestone` vorliegt, ist
   die Übertragbarkeit des Meilensteins auf NERVA **eine Vermutung, keine
   Tatsache**.

## Protokollvorlage

Jedes Experiment erhält eine ID `E-##` und diese Abschnitte:

| Abschnitt | Inhalt |
|---|---|
| Fragestellung | welche formale Aussage wird geprüft? |
| Lean-Bezug | Modul, Satzname, verwendete Annahmen |
| Versuchsaufbau | Meßgrößen, Reizfolgen, Dauer |
| Parameter | Werte und Begründung |
| Kriterium | die im Voraus festgelegte Entscheidungsschwelle |
| Ergebnis | Messwerte |
| Interpretation | bestätigt, widerlegt, oder unentschieden |
| Grenzen | was der Versuch *nicht* zeigt |

## Stand

| ID | Experiment | Lean-Bezug | Status |
|---|---|---|---|
| E-1 | Zwei Assoziationen nacheinander erwerben und gemeinsam abrufen | `Research.Tam.soft_milestone` | **offen** |
| E-2 | Selektivität: keine Kreuzrede zwischen den Kanälen | `Research.Tam.milestone_two_association` (`Selectivity`) | **offen** |
| E-3 | Erhaltung unter der Bedingung `rho · peak ≥ theta` | `Research.Tam.run_ab_wA_lt`, `Research.Tam.run_ab_wA_ge` | **offen** |
| E-4 | Verhalten bei `rho · peak < theta` (erwartetes Scheitern der Erhaltung) | `Research.Tam.run_ab_wA_lt` | **offen** |
| E-5 | Stabilität über lange Reizfolgen | `Research.Tam.soft_stability` | **offen** |

E-1 bis E-5 sind der experimentelle Kern des Meilensteins. Sie sind in
[`../ROADMAP.md`](../ROADMAP.md) unter M3.3 verortet.

## Vorbereitete Rust-Bezugspunkte

Die folgenden Stellen der Bibliothek sind die naheliegenden
Messpunkte. Sie sind **nicht** validiert — die Angabe ersetzt kein Experiment.

| Beobachtung | naheliegende Stelle |
|---|---|
| Gewichtsentwicklung je Kanal | `learning/` (Gewichtsspeicher) |
| Lerndruck je Kanal | `learning/bounds.rs` |
| Homöostatische Begrenzung | `homeostasis.rs` |
| Konkurrenz um Budget | `competition.rs` |
| Spurabfall | `decay.rs` |
| STDP-Kopplung | `pair_stdp.rs` |

Die Rust-Bibliothek liegt in `main/NERVA/` (Git-Stand `455a1e4`).
