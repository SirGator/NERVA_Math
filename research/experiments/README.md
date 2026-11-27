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
| E-1 | Zwei Assoziationen nacheinander erwerben und gemeinsam abrufen | `Research.Tam.soft_milestone`, `Research.Tam.milestone_joint` | **offen** |
| E-2 | Selektivität: keine Kreuzrede zwischen den Kanälen | `Research.Tam.milestone_two_association` (`Selectivity`) | **offen** |
| E-3 | Erhaltung unter der Bedingung `rho · peak ≥ theta` | `Research.Tam.run_ab_wA_lt`, `Research.Tam.run_ab_wA_ge` | **offen** |
| E-4 | Verhalten bei `rho · peak < theta` (erwartetes Scheitern der Erhaltung) | `Research.Tam.run_ab_wA_lt` | **offen** |
| E-5 | Stabilität über lange Reizfolgen | `Research.Tam.soft_stability` | **offen** |
| E-6 | Erhaltungshorizont: ab wie vielen B-Erfahrungen ist A vergessen? | `Research.Tam.retention_horizon`, `Research.Tam.tam_no_durable_retention_A` | **offen** |
| E-7 | Kanalkopplung: reagiert `wA` auf `wB`? | `Research.Tam.milestone_update_coupled`, `Research.Tam.updateA_strict` | **offen** |
| E-8 | Kanalunabhängigkeit der Lernprozesse | `Research.Tam.milestone_channel_dependent` | **offen** |

E-1 bis E-5 sind der experimentelle Kern des Meilensteins. Sie sind in
[`../ROADMAP.md`](../ROADMAP.md) unter M3.3 verortet.

E-6 bis E-8 sind die **Gegenexperimente** zu den negativen Ergebnissen aus
`LR-0011` und `LR-0012`. Sie prüfen nicht, ob der Meilenstein gelingt, sondern
ob die im Modell bewiesenen *Grenzen* in der Implementierung auftreten:

* **E-6** prüft die *Vorhersage* des Modells: der Erhaltungshorizont ist
  keine Eigenschaft des Modells allein, sondern eine Funktion der Parameter
  (`theta`, `rho`, `peak`, `eta`, `d`). Misst man in der Bibliothek einen
  deutlich längeren Horizont, stimmt die Modellabbildung nicht.
* **E-7** und **E-8** prüfen, ob die Kopplung über den postsynaptischen Antrieb
  in der Bibliothek messbar ist. Ein *negatives* Ergebnis (keine meßbare
  Kopplung) wäre ein Hinweis darauf, dass die Modellabbildung zu grob ist;
  ein *positives* bestätigt, dass `ChannelIndependence` in NERVA praktisch
  nicht erfüllt ist — mit allen Konsequenzen für G3 und G5.

> **Vorrang.** E-1 bis E-3 haben Vorrang vor E-6 bis E-8: Solange nicht
> einmal die Grundübertragbarkeit des Meilensteins geprüft ist, sagen
> Experimente zu seinen Grenzen wenig aus.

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
