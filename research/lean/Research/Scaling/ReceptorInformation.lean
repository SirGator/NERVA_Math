module

public import Mathlib
public import Research.Perception.InformationPreservation

@[expose] public section

/-! LR-0074 · NSCRD. Addressed levels and canonical descriptions of bounded changes. -/
namespace Research.Scaling.ReceptorInformation

abbrev Frame (r b : ℕ) := Fin r → Fin (2^b)

theorem frame_count (r b : ℕ) : Fintype.card (Frame r b) = 2^(b*r) := by
  simp [Frame, pow_mul]

def levels {r b : ℕ} (x : ℕ → Frame r b) (t : ℕ) (i : Fin r) : ℤ := (x t i).val

open Research.Perception.InformationPreservation

theorem frames_recover {r b : ℕ} (x : ℕ → Frame r b) (t : ℕ) (i : Fin r) :
    levels x 0 i + ∑ j ∈ Finset.range t, events (levels x) j i = levels x t i :=
  recover _ t i

theorem frames_offset {r b : ℕ} (x y : ℕ → Frame r b) :
    events (levels x) = events (levels y) ↔
      ∀ t i, levels x t i - levels y t i = levels x 0 i - levels y 0 i :=
  equal_events_iff _ _

/-- Each support is supplied with an ordered list of nonzero choices. -/
abbrev Delta (r a q : ℕ) :=
  Σ j : Fin (a+1), {s : Finset (Fin r) // s.card = j.val} × (Fin j.val → Fin q)

theorem delta_count (r a q : ℕ) : Fintype.card (Delta r a q) =
    ∑ j ∈ Finset.range (a+1), r.choose j * q^j := by
  simp only [Delta, Fintype.card_sigma, Fintype.card_prod, Fintype.card_finset_len,
    Fintype.card_fun, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun j => r.choose j * q^j) (a+1)

theorem bounded_changes {r a q : ℕ} {X : Type*} [Fintype X]
    (describe : X → Delta r a q) (canonical : Function.Injective describe) :
    Fintype.card X ≤ ∑ j ∈ Finset.range (a+1), r.choose j * q^j :=
  (Fintype.card_le_of_injective describe canonical).trans_eq (delta_count r a q)

end Research.Scaling.ReceptorInformation
