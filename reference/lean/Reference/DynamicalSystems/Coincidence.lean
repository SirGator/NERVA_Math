import Mathlib

/-! # Zeitfenster als endliche Beobachtung eines Ereignisstroms

Die Beobachtung bildet ein geschlossenes Zeitintervall auf die Menge der
darin auftretenden Quellen ab. Sie verwendet weder Gewichte noch Lernregeln.
-/

namespace Reference.Coincidence

structure Arrival (Source : Type*) where
  source : Source
  time : ℕ

variable {Source : Type*} [DecidableEq Source]

def sourceMask (arrivals : List (Arrival Source)) (source : Source) : Bool :=
  arrivals.any fun arrival => decide (arrival.source = source)

def observe (start width : ℕ) (arrivals : List (Arrival Source)) (source : Source) : Bool :=
  arrivals.any fun arrival =>
    decide (arrival.source = source ∧ start ≤ arrival.time ∧ arrival.time ≤ start + width)

theorem observe_of_contained {start width : ℕ} {arrivals : List (Arrival Source)}
    (h : ∀ arrival ∈ arrivals, start ≤ arrival.time ∧ arrival.time ≤ start + width) :
    observe start width arrivals = sourceMask arrivals := by
  funext source
  apply Bool.eq_iff_iff.mpr
  simp only [observe, sourceMask, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨arrival, hm, hs, _⟩
    exact ⟨arrival, hm, hs⟩
  · rintro ⟨arrival, hm, hs⟩
    exact ⟨arrival, hm, hs, h arrival hm⟩

theorem observe_append_after {start width : ℕ} (received later : List (Arrival Source))
    (h : ∀ arrival ∈ later, start + width < arrival.time) :
    observe start width (received ++ later) = observe start width received := by
  funext source
  apply Bool.eq_iff_iff.mpr
  simp only [observe, List.any_eq_true, List.mem_append, decide_eq_true_eq]
  constructor
  · rintro ⟨arrival, hm | hm, hs, hlo, hhi⟩
    · exact ⟨arrival, hm, hs, hlo, hhi⟩
    · exact False.elim ((not_lt_of_ge hhi) (h arrival hm))
  · rintro ⟨arrival, hm, hs, hlo, hhi⟩
    exact ⟨arrival, Or.inl hm, hs, hlo, hhi⟩

theorem observe_at_edge (start width : ℕ) (first second : Source) :
    observe start width [⟨first, start⟩, ⟨second, start + width⟩] =
      sourceMask [⟨first, start⟩, ⟨second, start + width⟩] := by
  apply observe_of_contained
  simp

theorem observe_past_edge (start width : ℕ) (first second : Source) :
    observe start width [⟨first, start⟩, ⟨second, start + width + 1⟩] =
      sourceMask [⟨first, start⟩] := by
  calc
    _ = observe start width [⟨first, start⟩] :=
      observe_append_after [⟨first, start⟩] [⟨second, start + width + 1⟩] (by simp)
    _ = _ := observe_of_contained (by simp)

end Reference.Coincidence
