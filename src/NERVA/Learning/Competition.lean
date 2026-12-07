/-
# NERVA — Wettbewerb zwischen eingehenden Synapsen (Budget)

Portiert `src/learning/competition.rs`:

* `fallbackShare` — die Rückfallverteilung von NERVA, wenn das Budget die Kapazität
  der positiven Gewichte übersteigt.
* `effectiveBudget` — das wirksame Budget: nie mehr als die Kapazität der positiven
  Gewichte.
* `projectLinear` — die proportionale Projektion (der nicht gesättigte Fall).

Die zentralen Sätze sind:

* `fallbackShare_pos` — **der Mangel der NERVA-Regel**: die Rückfallverteilung weist
  auch **Null-Gewichten** einen positiven Anteil zu, belebt also tote Synapsen wieder.
* `effectiveBudget_no_fallback` — **die Verbesserung**: mit dem wirksamen Budget
  entfällt der Rückfall; das Budget überschreitet die Kapazität der positiven Gewichte
  nie.
* `projectLinear_sum` — **Budgeterhaltung**: die Summe der projizierten Gewichte
  bleibt das Budget.
* `projectLinear_no_revival` — **keine Wiederbelebung**: ein Nullgewicht bleibt null.
* `projectLinear_order` — **Ordnungserhaltung**: größere Gewichte bleiben größere
  Gewichte.
-/
import Mathlib
import NERVA.Core.Basic

namespace NERVA

noncomputable section

/-! ## Der Rückfall von NERVA -/

/-- Die Rückfallverteilung von NERVA: der Überschuss des Budgets über die Kapazität
der positiven Gewichte wird **auch auf die Null-Gewichte** verteilt.
Rust: `competition::project`, Zweig `budget > 2 * positive`. -/
def fallbackShare (budget : ℝ) (positiveCount totalCount : ℕ) : ℝ :=
  (budget - 2 * positiveCount) / (totalCount - positiveCount)

/-- **Der Mangel der NERVA-Regel.** Ist das Budget größer als die Kapazität der
positiven Gewichte, so ist der Rückfallanteil strikt positiv: auch Synapsen mit
Gewicht `0` erhalten einen positiven Anteil und werden damit wiederbelebt. -/
theorem fallbackShare_pos {budget : ℝ} {positiveCount totalCount : ℕ}
    (h₁ : 2 * positiveCount < budget) (h₂ : positiveCount < totalCount) :
    0 < fallbackShare budget positiveCount totalCount := by
  unfold fallbackShare
  have hcast : (positiveCount : ℝ) < (totalCount : ℝ) := by exact_mod_cast h₂
  have hd : 0 < (totalCount : ℝ) - (positiveCount : ℝ) := sub_pos.mpr hcast
  have hn : 0 < budget - 2 * positiveCount := by linarith
  exact div_pos hn hd

/-! ## Das wirksame Budget (Verbesserung) -/

/-- Das wirksame Budget: höchstens die Kapazität der positiven Gewichte
(`2` je positives Gewicht). -/
def effectiveBudget (budget : ℝ) (positiveCount : ℕ) : ℝ := min budget (2 * positiveCount)

/-- Das wirksame Budget überschreitet die Kapazität der positiven Gewichte nie. -/
theorem effectiveBudget_le (budget : ℝ) (positiveCount : ℕ) :
    effectiveBudget budget positiveCount ≤ 2 * positiveCount := min_le_right _ _

/-- Die Projektion eines einzelnen Gewichts: Nullgewichte bleiben null, positive
Gewichte werden proportional skaliert und auf die Kapazität `2` beschnitten.
Rust: `competition::project` ohne Rückfallverteilung. -/
def projectWeight (w scale : ℝ) : ℝ := if w ≤ 0 then 0 else min 2 (w * scale)

/-- **Nullgewichte werden nicht wiederbelebt.** -/
theorem projectWeight_zero (scale : ℝ) : projectWeight 0 scale = 0 := by
  simp [projectWeight]

/-- Die Projektion hält die Kapazität `2` ein. -/
theorem projectWeight_le_two (w scale : ℝ) : projectWeight w scale ≤ 2 := by
  by_cases hw : w ≤ 0
  · simp [projectWeight, hw]
  · rw [projectWeight, if_neg hw]
    exact min_le_left _ _

/-- Ist das Budget größer als die Kapazität, wird es auf die Kapazität reduziert —
/ damit entfällt der Rückfall, der tote Synapsen beleben würde. -/
theorem effectiveBudget_no_fallback {budget : ℝ} {positiveCount : ℕ}
    (h : 2 * positiveCount ≤ budget) :
    effectiveBudget budget positiveCount = 2 * positiveCount := by
  simp [effectiveBudget, h]

/-! ## Die proportionale Projektion -/

/-- Die proportionale Projektion eines eingehenden Rudels: jedes Gewicht wird mit
dem gleichen Faktor skaliert. Rust: `competition::project` ohne Sättigung. -/
def projectLinear (w : ℕ → ℝ) (s : Finset ℕ) (budget : ℝ) : ℕ → ℝ :=
  fun i => w i * (budget / ∑ j ∈ s, w j)

/-- **Budgeterhaltung.** Die Summe der projizierten Gewichte ist das Budget. -/
theorem projectLinear_sum (w : ℕ → ℝ) (s : Finset ℕ) (budget : ℝ)
    (hne : (∑ j ∈ s, w j) ≠ 0) :
    ∑ i ∈ s, projectLinear w s budget i = budget := by
  simp only [projectLinear]
  rw [← Finset.sum_mul]
  field_simp

/-- **Keine Wiederbelebung.** Ein Gewicht von `0` bleibt `0`. -/
theorem projectLinear_no_revival (w : ℕ → ℝ) (s : Finset ℕ) (budget : ℝ) {i : ℕ}
    (hi : i ∈ s) (hw : w i = 0) :
    projectLinear w s budget i = 0 := by
  simp [projectLinear, hw]

/-- **Ordnungserhaltung.** Größere Gewichte bleiben größere Gewichte. -/
theorem projectLinear_order (w : ℕ → ℝ) (s : Finset ℕ) (budget : ℝ) {i j : ℕ}
    (hne : (∑ k ∈ s, w k) ≠ 0) (hb : 0 ≤ budget) (hsum : 0 < ∑ k ∈ s, w k)
    (hw : w i ≤ w j) :
    projectLinear w s budget i ≤ projectLinear w s budget j := by
  have hscale : 0 ≤ budget / ∑ k ∈ s, w k := div_nonneg hb hsum.le
  simp only [projectLinear]
  exact mul_le_mul_of_nonneg_right hw hscale

end
end NERVA
