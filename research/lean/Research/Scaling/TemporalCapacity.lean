module

public import Mathlib

@[expose] public section

/-! LR-0074 · NSCRD. A silent symbol accompanies every first arrival alphabet. -/
namespace Research.Scaling.TemporalCapacity

abbrev Raster (n b : ℕ) := Fin n × Fin b → Bool
abbrev Onset (n b : ℕ) := Fin n → Option (Fin b)

theorem raster_count (n b : ℕ) : Fintype.card (Raster n b) = 2^(n*b) := by
  simp [Raster]

theorem onset_count (n b : ℕ) : Fintype.card (Onset n b) = (b+1)^n := by
  simp [Onset]

def refractory {b : ℕ} (f : Fin b → Bool) :=
  ∀ i j, i.val + 1 = j.val → f i = true → f j = false

open scoped Classical in
theorem refractory_strict {b : ℕ} (h : 2 ≤ b) :
    Fintype.card {f : Fin b → Bool // refractory f} < 2^b := by
  classical
  have bad : ¬ refractory (b:=b) (fun _ => true) := by
    intro ok
    have := ok ⟨0, by omega⟩ ⟨1, by omega⟩ rfl rfl
    contradiction
  simpa [Fintype.card_fun] using Fintype.card_subtype_lt bad

theorem same_count :
    ∃ x y : Fin 2 → Bool, x ≠ y ∧
      (Finset.univ.filter (fun i => x i)).card = (Finset.univ.filter (fun i => y i)).card := by
  exact ⟨![true,false], ![false,true], by decide⟩

end Research.Scaling.TemporalCapacity
