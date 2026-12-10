import Reference.FreeEnergy.FreeEnergyBounds
import Reference.FreeEnergy.StateInterpretation

/-! # Minimale freie Energie garantiert keine unterscheidbare Repräsentation -/

namespace Reference.FreeEnergy

/-- Beide Zustände und beide Beobachtungen sind fair und unabhängig. -/
noncomputable def independentBinary : GenerativeModel Bool Bool where
  joint := ⟨fun _ => 1 / 4, fun _ => by norm_num, by
    rw [Fintype.sum_prod_type]
    norm_num [Fintype.sum_bool]⟩

theorem independentBinary_evidence (o : Bool) : independentBinary.evidence o = 1 / 2 := by
  norm_num [GenerativeModel.evidence, independentBinary, Fintype.sum_bool]

theorem independentBinary_evidence_pos (o : Bool) : 0 < independentBinary.evidence o := by
  rw [independentBinary_evidence]
  norm_num

theorem independentBinary_posterior (o : Bool) :
    independentBinary.posterior o (independentBinary_evidence_pos o) =
      Distribution.bernoulli (1 / 2) (by constructor <;> norm_num) := by
  apply Distribution.eq_of_true_mass_eq
  rw [Distribution.bernoulli_true]
  change (1 / 4 : ℝ) / independentBinary.evidence o = 1 / 2
  rw [independentBinary_evidence]
  norm_num

/-- Ein konstanter Decoder erreicht bei beiden Beobachtungen das exakte Minimum.
Die verschiedenen Beobachtungen sind anhand seiner Ausgaben ununterscheidbar. -/
theorem constant_decoder_attains_minimum :
    ∃ decode : StateInterpretation Bool Bool,
      (∀ o, independentBinary.Supports o (decode o) ∧
        freeEnergy independentBinary o (decode o) = -Real.log (independentBinary.evidence o)) ∧
      decode false = decode true := by
  refine ⟨fun _ => Distribution.bernoulli (1 / 2) (by constructor <;> norm_num), ?_, rfl⟩
  intro o
  rw [← independentBinary_posterior o]
  have ho := independentBinary_evidence_pos o
  have hs := independentBinary.posterior_supports o ho
  exact ⟨hs, (freeEnergy_eq_min_iff independentBinary o ho _ hs).mpr rfl⟩

end Reference.FreeEnergy
