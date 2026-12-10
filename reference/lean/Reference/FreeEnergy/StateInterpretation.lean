import Reference.FreeEnergy.GenerativeModel

/-! # Vorab festgelegte Zustandsinterpretationen -/

namespace Reference.FreeEnergy

/-- Eine Auswertung ordnet einem Zustand eine Verteilung zu. -/
abbrev StateInterpretation (X S : Type*) [Fintype S] := X → Distribution S

namespace Distribution

/-- `true` erhält Masse `x`, `false` die Komplementärmasse. -/
noncomputable def bernoulli (x : ℝ) (hx : x ∈ Set.Icc 0 1) : Distribution Bool where
  mass s := if s then x else 1 - x
  nonneg s := by cases s <;> simp [hx.1, sub_nonneg.mpr hx.2]
  total := by rw [Fintype.sum_bool]; simp

@[simp] theorem bernoulli_true (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    (bernoulli x hx).mass true = x := rfl

/-- Für binäre Verteilungen bestimmt die Masse von `true` beide Koordinaten. -/
theorem eq_of_true_mass_eq {q p : Distribution Bool} (h : q.mass true = p.mass true) : q = p := by
  apply Distribution.ext
  funext s
  cases s
  · have hq := q.total
    have hp := p.total
    rw [Fintype.sum_bool] at hq hp
    linarith
  · exact h

end Distribution
end Reference.FreeEnergy
