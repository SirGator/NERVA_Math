# Beweiskatalog

Dieser Ordner ist das **Register** der formalen Beweise: Welcher Satz steht
wo, welche Annahmen trägt er, und welche Untersuchung hat ihn erzeugt?

Die Quelle der Wahrheit sind die Lean-Module; dieses Verzeichnis verweist auf
sie und ordnet sie ein.

## Modulübersicht

| Modul | Zeilen | Inhalt | Untersuchung |
|---|---|---|---|
| `Research.Framework` | Rahmen, `run`, `System.Reachable`, `System.LocalRule` | `LR-0001` |
| `Research.Goals` | G0–G7, Meilenstein-Prädikate | `LR-0002` |
| `Research.Dependencies` | Abhängigkeiten zwischen den Zielen | `LR-0006` |
| `Research.Necessary` | notwendige Bedingungen, Unmöglichkeitsaussagen | `LR-0004` |
| `Research.Counterexamples` | formale Gegenbeispiele | `LR-0003` |
| `Research.Model.TwoAssociation` | Zwei-Assoziations-Modell, erster Meilenstein | `LR-0005` |
| `Research.Model.SoftLanding` | Übertragung auf die weiche Landung | `LR-0008` |
| `Research.NERVALink` | Anknüpfung an die Bibliotheksverifikation | `LR-0009` |

## Satzregister

### Rahmen — `LR-0001`

| Satz | Art | Annahmen |
|---|---|---|
| `Research.abs_sub_le_sum` | Hilfssatz | — |
| `Research.System.runFrom` / `run` | Definition | — |
| `Research.System.run_nil`, `run_cons`, `run_append`, `run_singleton` | Rechenregeln | — |
| `Research.System.Reachable` / `System.ReachableFrom` | Definition | A3 |
| `Research.System.reachable_run` | Lemma | — |
| `Research.System.reachable_initial` | Lemma | — |
| `Research.System.reachable_advance` | Lemma | — |
| `Research.System.LocalRule` | Definition | A6 |

### Sollzustände — `LR-0002`

| Satz | Art |
|---|---|
| `Research.System.Separates`, `Research.System.CloserTo` | Definition |
| `Research.G0` | Definition |
| `Research.G0.local_step` | Satz (Erhaltung von G0) |
| `Research.G1` … `Research.G7` | Definition |
| `Research.Acquisition`, `Retention`, `Selectivity`, `Stability`, `Locality` | Definition |

### Notwendige Bedingungen — `LR-0004`

| Satz | Art | Annahmen |
|---|---|---|
| `Research.G0_G1_gap_le` | Notwendigkeit | — |
| `Research.G0_G2_gap_le` | Notwendigkeit | — |
| `Research.G0_G5_gap_le` | Notwendigkeit | — |
| `Research.G0_local_update_bound` | Notwendigkeit | — |
| `Research.G0_local_readout_bound` | Notwendigkeit | — |
| `Research.G4_reading_bound` | Notwendigkeit | A4 |
| `Research.G2_requires_reachable_change` | Notwendigkeit | A3 |
| `Research.Locality_no_cross_talk` | Notwendigkeit | A6 |
| `Research.Locality_update_determined` | Notwendigkeit | A6 |
| `Research.constant_response_no_G1` | Unmöglichkeit | — |
| `Research.frozen_memory_no_G2` | Unmöglichkeit | — |

### Abhängigkeiten — `LR-0006`

| Satz | Art |
|---|---|
| `Research.G5_implies_G2` | Abhängigkeit |
| `Research.G5_implies_G1` | Abhängigkeit |
| `Research.G3_implies_G1` | Abhängigkeit |
| `Research.G3_implies_G2_exists` | Abhängigkeit |
| `Research.G4_implies_G1` | Abhängigkeit |
| `Research.G6_implies_G1` | Abhängigkeit |
| `Research.G7_implies_G1` | Abhängigkeit |
| `Research.dependencyEdges` | Definition (8 Kanten) |
| `Research.dependencyEdges_acyclic` | Azyklizität |

### Gegenbeispiele — `LR-0003`

| Satz | Art |
|---|---|
| `Research.rigidSystem`, `brittleSystem`, `growingSystem` | Definition |
| `Research.rigid_not_G1`, `rigid_not_G2` | Widerlegung |
| `Research.rigid_is_stable` | Gegenbeweis-Abgrenzung |
| `Research.brittle_not_G2` | Widerlegung |
| `Research.growing_not_G0` | Widerlegung |
| `Research.uniform_update_no_selectivity` | Widerlegung |

### Zwei-Assoziations-Modell — `LR-0005`

| Satz | Art | Annahmen |
|---|---|---|
| `Research.Tam.Params.Valid`, `Research.Tam.Params.gap` | Definition | A1 |
| `Research.Tam.clamp_lt_self` | Hilfssatz | — |
| `Research.Tam.State.Inv` | Invariante | A1 |
| `Research.Tam.drive_pos`, `Research.Tam.advance_inv`, `Research.Tam.initial_inv` | Invariante | A1 |
| `Research.Tam.inv_reachable` | Invariante über alle Reizfolgen | A1 |
| `Research.Tam.mem_le`, `readout_le`, `respond_le` | Schranken | A1 |
| `Research.Tam.run_a`, `run_b` | Zustandsübergänge | A1 |
| `Research.Tam.run_ab_wA_lt` | **Unmöglichkeit** (Erhaltung scheitert) | A1, ¬A2 |
| `Research.Tam.run_ab_wA_ge` | **Erhaltung** | A1, A2 |
| `Research.Tam.tam_locality` | Lokalität | A6 |
| `Research.Tam.milestone_two_association` | **Existenz / Meilenstein** | A1, A2 |
| `Research.Tam.milestone_concrete` | Meilenstein (konkretes Parameterset) | A1, A2 |

### Weiche Landung — `LR-0008`

| Satz | Art | Annahmen |
|---|---|---|
| `Research.Tam.softStepUp_pos` | Hilfssatz | — |
| `Research.Tam.softUpdate_up`, `softUpdate_down` | Richtung | — |
| `Research.Tam.softUpdate_progress` | Fortschritt | — |
| `Research.Tam.softUpdate_mono` | Monotonie | — |
| `Research.Tam.softUpdate_lt_max` | **Unmöglichkeit** (Schranke nicht erreichbar) | — |
| `Research.Tam.softBounds`, `advanceSoft_bounds` | Schrankenerhaltung | A1 |
| `Research.Tam.inv_reachable_soft`, `mem_le_soft`, `respond_le_soft` | Invarianten | A1 |
| `Research.Tam.soft_stability` | G0 | A1 |
| `Research.Tam.run_a_soft`, `run_b_soft` | Zustandsübergänge | A1 |
| `Research.Tam.run_ab_wA_ge_soft` | Erhaltung | A1, A2 |
| `Research.Tam.soft_locality` | Lokalität | A6 |
| `Research.Tam.soft_milestone` | **Meilenstein mit der Produktivregel** | A1, A2 |

### Brücke zur Bibliothek — `LR-0009`

| Satz | Art | Annahmen |
|---|---|---|
| `NERVALink.decayFactor_range` | Schranke | A7 |
| `NERVALink.decayFactor_mono` | Monotonie | A7 |
| `NERVALink.decayFactor_half` | exakte Halbwertszeit | A7 |
| `NERVALink.hard_clamp_quantizes` | Eigenschaft des Klemm-Schritts | — |
| `NERVALink.soft_landing_distinguishes` | Trennschärfe der weichen Landung | — |
| `NERVALink.soft_landing_never_reaches_bound` | Unmöglichkeit | — |
| `NERVALink.soft_landing_preserves_bounds` | Schrankenerhaltung | — |
| `NERVALink.soft_landing_no_drive` | Nicht-Beeinträchtigung | — |

## Zertifizierung

Die abgeschlossenen Beweise sind von Lean geprüft. Zur Kontrolle:

```bash
cd NERVA_lean
lake build                       # beide Bibliotheken
./check.sh                       # zusätzlich: keine 'sorry'/'admit'
lake env lean                    # #print axioms Research.Tam.soft_milestone
```
