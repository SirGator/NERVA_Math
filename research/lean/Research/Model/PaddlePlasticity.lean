import Research.Framework

/-! # Bedingte Effekte im Schläger-Ball-Versuch -/

namespace Research.PaddlePlasticity

/-- Der Wert eines Testlaufs, abhängig vom Schaltzustand der drei Mechanismen. -/
abbrev Outcome := Bool → Bool → Bool → ℤ

/-- Effekt des ersten Mechanismus bei festgelegtem Zustand der anderen beiden. -/
def firstContrast (f : Outcome) (b c : Bool) : ℤ :=
  f true b c - f false b c

/-- Vier gleich gewichtete Hintergrundbedingungen, ohne Division. -/
def balancedContrast (f : Outcome) : ℤ :=
  firstContrast f false false + firstContrast f false true
    + firstContrast f true false + firstContrast f true true

/-- Der Gesamteffekt hat eine exakte Zerlegung in einzelne Schaltvorgänge.
Eine andere Einschaltreihenfolge kann andere bedingte Summanden liefern. -/
theorem joint_change_decomposes (f : Outcome) :
    f true true true - f false false false =
      firstContrast f false false +
        (f true true false - f true false false) +
        (f true true true - f true true false) := by
  unfold firstContrast
  ring

/-- Vier strikt negative Kontraste erzwingen einen negativen Mittelwert. -/
theorem consistent_suppression (f : Outcome)
    (h : ∀ b c, firstContrast f b c < 0) : balancedContrast f < 0 := by
  have h00 := h false false
  have h01 := h false true
  have h10 := h true false
  have h11 := h true true
  unfold balancedContrast
  omega

/-- Ein negativer Mittelwert kann einen positiven Einzelkontrast enthalten.
Der Zeuge verwendet ausschließlich nichtnegative Motorpulszahlen. -/
theorem negative_average_allows_increase :
    ∃ f : Outcome, (∀ a b c, 0 ≤ f a b c) ∧ balancedContrast f < 0 ∧
      0 < firstContrast f true true := by
  let f : Outcome := fun a b c => if a then if b && c then 4 else 0 else 3
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a b c
    cases a <;> cases b <;> cases c <;> decide
  · decide
  · decide

end Research.PaddlePlasticity
