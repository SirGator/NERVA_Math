module

public import Mathlib.Data.Nat.Basic

public section

/-! # Strukturentscheidungen an abgeschlossenen Ereignisbatches -/

namespace Research.RecruitedDevelopmentBatch

/-- Die Struktursteuerung liest Zeit und Spikezahl eines abgeschlossenen Batches. -/
structure Batch where
  time : ℕ
  spikes : ℕ

/-- Fristberechnung der Bibliothek in mathematischen natürlichen Zahlen. -/
def nextDeadline (period time : ℕ) : ℕ :=
  time + (period - time % period)

/-- Die Restrechnung ergibt das nächste Vielfache der Periode. -/
theorem nextDeadline_eq_multiple {period : ℕ} (h : 0 < period) (time : ℕ) :
    nextDeadline period time = period * (time / period + 1) := by
  have remainder := Nat.mod_lt time h
  have split := Nat.mod_add_div time period
  unfold nextDeadline
  rw [Nat.mul_succ]
  omega

/-- Bei positiver Periode liegt die nächste Frist strikt in der Zukunft. -/
theorem nextDeadline_future {period : ℕ} (h : 0 < period) (time : ℕ) :
    time < nextDeadline period time := by
  have remainder := Nat.mod_lt time h
  unfold nextDeadline
  omega

/-- Spike-gesteuertes Wachstum und fälliges Pruning sind getrennte lokale Auslöser. -/
def requests (due : Option ℕ) (batch : Batch) : Bool × Bool :=
  (decide (0 < batch.spikes), due.any fun t => decide (t ≤ batch.time))

/-- Ein Batch ohne Spikes vor der nächsten Frist löst weder Wachstum noch
Pruning aus. -/
theorem quiet_before_deadline {batch : Batch} {due : ℕ}
    (hquiet : batch.spikes = 0) (hearly : batch.time < due) :
    requests (some due) batch = (false, false) := by
  simp [requests, hquiet, Nat.not_le_of_lt hearly]

/-- Die Pruning-Frist ist einschließlich ihres Randzeitpunkts fällig. -/
theorem pruning_due_at_boundary (spikes due : ℕ) :
    (requests (some due) ⟨due, spikes⟩).2 = true := by
  simp [requests]

/-- Der Pruning-Takt springt nach einer erreichten Frist zum nächsten
Vielfachen. Der abgeschlossene Batch bleibt die einzige Eingabe. -/
def step (period : ℕ) (due : Option ℕ) (batch : Batch) : Option ℕ :=
  if (requests due batch).2 then some (nextDeadline period batch.time) else due

/-- Bei unverändertem Ereignisstrom ist der Endzustand des Takts
unabhängig davon, wo der Aufrufer seine Laufhorizonte setzt. -/
theorem deadline_replay_append (period : ℕ) (due : Option ℕ) (left right : List Batch) :
    (left ++ right).foldl (step period) due =
      right.foldl (step period) (left.foldl (step period) due) :=
  List.foldl_append

end Research.RecruitedDevelopmentBatch
