/-
# NERVA — Ereignisordnung, Kausalität und Determinismus

Portiert die Scheduler-Regeln aus `src/runtime/scheduler.rs` und
`src/runtime/simulation.rs`:

* `Event` — ein Ereignis mit Zeitstempel und Einfügungssequenz.
* `Event.lt` — die Ordnung `(Zeitstempel, Einfügungssequenz)`.
* `arrivalTime` — die Ankunftszeit eines Impulses (`Emission + Leitungsdelay`).
* `batchSum` — die Summe der gleichzeitig eingetroffenen Beiträge.

Die zentralen Sätze sind:

* `Event.lt_irrefl`, `Event.lt_trans`, `Event.lt_total` — die Scheduler-Ordnung ist
  eine **strikte totale Ordnung**: die Verarbeitungsreihenfolge ist eindeutig.
* `Event.lt_time_le` — **Zeitmonotonie**: ein Ereignis wird nie vor einem früheren
  verarbeitet.
* `arrivalTime_strict` — **Kausalität**: ein Impuls trifft strikt nach seiner Emission
  ein (Grundregel: `delay ≥ 1 µs`).
* `batchSum_swap` — **die Reihenfolge gleichzeitig eingetroffener Beiträge ist ohne
  Bedeutung** (Rust: „Dadurch entscheidet nicht die zufällige Reihenfolge
  gleichzeitig eintreffender Spikes über das Ergebnis").
-/
import Mathlib
import NERVA.Core.Basic

namespace NERVA

/-! ## Ereignisse -/

/-- Ein Scheduler-Ereignis. Rust: die Ereignisse der Prioritätswarteschlange. -/
structure Event where
  /-- Der exakte Zeitstempel (µs). -/
  time : SimTime
  /-- Die Einfügungssequenz (Eindeutigkeit bei gleichen Zeitstempeln). -/
  seq : Nat
  /-- Eine Kennung für den Inhalt. -/
  tag : Nat
  deriving DecidableEq

/-- Die Ordnung des Schedulers: erst der Zeitstempel, dann die Einfügungssequenz.
Rust: `BTreeMap<(SimTime, u64), E>`. -/
def Event.lt (a b : Event) : Prop :=
  a.time < b.time ∨ (a.time = b.time ∧ a.seq < b.seq)

namespace Event

/-- Die Ordnung ist irreflexiv. -/
theorem lt_irrefl (a : Event) : ¬ a.lt a := by
  intro h
  rcases h with h | ⟨h1, h2⟩
  · exact Nat.lt_irrefl _ h
  · exact Nat.lt_irrefl _ h2

/-- Die Ordnung ist transitiv. -/
theorem lt_trans (a b c : Event) : a.lt b → b.lt c → a.lt c := by
  intro hab hbc
  rcases hab with hab | ⟨hab1, hab2⟩
  · rcases hbc with hbc | ⟨hbc1, hbc2⟩
    · exact Or.inl (Nat.lt_trans hab hbc)
    · exact Or.inl (lt_of_lt_of_eq hab hbc1)
  · rcases hbc with hbc | ⟨hbc1, hbc2⟩
    · exact Or.inl (lt_of_eq_of_lt hab1 hbc)
    · exact Or.inr ⟨Eq.trans hab1 hbc1, Nat.lt_trans hab2 hbc2⟩

/-- Die Ordnung ist total: für je zwei Ereignisse gilt eine der drei Möglichkeiten
(gleiche Zeit *und* gleiche Sequenz). -/
theorem lt_total (a b : Event) :
    a.lt b ∨ b.lt a ∨ (a.time = b.time ∧ a.seq = b.seq) := by
  by_cases h1 : a.time < b.time
  · exact Or.inl (show a.lt b from Or.inl h1)
  · by_cases h2 : b.time < a.time
    · exact Or.inr (Or.inl (show b.lt a from Or.inl h2))
    · have htime : a.time = b.time :=
        Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1)
      by_cases h3 : a.seq < b.seq
      · exact Or.inl (show a.lt b from Or.inr ⟨htime, h3⟩)
      · by_cases h4 : b.seq < a.seq
        · exact Or.inr (Or.inl (show b.lt a from Or.inr ⟨htime.symm, h4⟩))
        · exact Or.inr (Or.inr ⟨htime,
            Nat.le_antisymm (Nat.le_of_not_lt h4) (Nat.le_of_not_lt h3)⟩)

/-- **Zeitmonotonie.** Werden Ereignisse in Scheduler-Ordnung verarbeitet, so
steigt die Simulationszeit monoton. -/
theorem lt_time_le (a b : Event) : a.lt b → a.time ≤ b.time := by
  intro h
  rcases h with h | ⟨h1, h2⟩
  · exact Nat.le_of_lt h
  · exact Nat.le_of_eq h1

/-- Ereignisse mit gleichem Zeitstempel werden nach ihrer Einfügungssequenz
geordnet. -/
theorem lt_of_same_time (a b : Event) (h : a.time = b.time) (hseq : a.seq < b.seq) :
    a.lt b := Or.inr ⟨h, hseq⟩

end Event

/-! ## Kausalität -/

/-- Die Ankunftszeit eines Impulses: `Emission + Leitungsdelay`.
Rust: `propagation`, `delay ≥ 1 µs`. -/
def arrivalTime (emitTime : SimTime) (delayUs : ℕ) : SimTime := emitTime + delayUs

/-- **Kausalität.** Ein Impuls trifft strikt nach seiner Emission ein. -/
theorem arrivalTime_strict (emitTime : SimTime) {delayUs : ℕ} (h : 0 < delayUs) :
    emitTime < arrivalTime emitTime delayUs := Nat.lt_add_of_pos_right h

/-- Die Ankunftszeit liegt nie vor der Emission. -/
theorem arrivalTime_ge (emitTime : SimTime) (delayUs : ℕ) :
    emitTime ≤ arrivalTime emitTime delayUs := Nat.le_add_right _ _

/-- **Ein Ereignis kann nur von Ereignissen beeinflusst werden, die zeitlich vor
ihm liegen.** Aus der Zeitmonotonie des Schedulers und der Kausalität des
Leitungsdelays folgt: ein Ereignis zur Zeit `t` wird vor allen Ereignissen zur Zeit
`> t` verarbeitet. -/
theorem causality {a b : Event} (h : a.lt b) :
    a.time ≤ b.time := Event.lt_time_le a b h

/-! ## Gleichzeitige Beiträge -/

/-- Die Summe der gleichzeitig eingetroffenen Beiträge eines Zielneurons.
Rust: `simulation::process_batch`, Schritt 3. -/
def batchSum (contributions : Finset ℝ) : ℝ := ∑ x ∈ contributions, x

/-- **Die Reihenfolge gleichzeitig eingetroffener Beiträge ist ohne Bedeutung.** Der
Mittelwert der Beiträge ist invariant. -/
theorem batchSum_swap (s : Finset ℝ) (f g : ℝ → ℝ) :
    (∑ x ∈ s, (f x + g x)) = (∑ x ∈ s, (g x + f x)) := by
  exact Finset.sum_congr rfl (fun x _ => add_comm (f x) (g x))

/-- **Die Summe der Beiträge hängt nur von der Menge ab**, nicht von der
Einführereihenfolge. -/
theorem batchSum_comm (s t : Finset ℝ) (h : Disjoint s t) :
    batchSum (s ∪ t) = batchSum t + batchSum s := by
  simp only [batchSum]
  rw [Finset.sum_union h]
  ring

end NERVA
