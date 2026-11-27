/-
# NERVA — formale Verifikation der neuronalen Regeln

Wurzelmodul. Alle Teodule werden hier zusammengeführt, damit `lake build` das gesamte
Projekt übersetzt.

Die Module folgen der Schichtung der Rust-Bibliothek:

| Lean-Modul                | Rust-Gegenstück                                    |
|----------------------------|----------------------------------------------------|
| `NERVA.Basic`              | `src/primitives/*`, `src/config/*`                 |
| `NERVA.Decay`              | `src/math/decay.rs`, LIF-Schritt                    |
| `NERVA.Dynamics`           | `src/core/dynamics.rs`                              |
| `NERVA.STDP`               | `src/learning/pair_stdp.rs`                         |
| `NERVA.WeightUpdate`       | `src/primitives/weight.rs`, `src/learning/bounds.rs`, `src/learning/weight_update.rs` |
| `NERVA.Utility`            | `src/learning/utility.rs`, `src/development/pruning.rs` |
| `NERVA.Homeostasis`        | `src/learning/homeostasis.rs`                       |
| `NERVA.Competition`        | `src/learning/competition.rs`                       |
| `NERVA.Events`             | `src/runtime/scheduler.rs`, `src/runtime/simulation.rs` |
| `NERVA.Improvements`       | mathematische Verbesserungen (neu)                 |
-/
import Mathlib
import NERVA.Basic
import NERVA.Decay
import NERVA.Dynamics
import NERVA.STDP
import NERVA.WeightUpdate
import NERVA.Utility
import NERVA.Homeostasis
import NERVA.Competition
import NERVA.Events
import NERVA.Improvements
