import Mathlib

namespace NERVA.Token

/-- Scalar excitation-inhibition step has a strict contraction factor
exactly on the open inhibition interval. -/
theorem excitationInhibition_contracts_iff (e h : ℝ) :
    |1 + e - h| < 1 ↔ e < h ∧ h < e + 2 := by
  rw [abs_lt]
  constructor <;> intro H <;> constructor <;> linarith [H.1, H.2]

/-- On an integer parameter grid with positive scale, the open real
interval becomes an inclusive range of inhibition ticks. -/
theorem excitationInhibition_ticks_iff (e h scale : ℤ) (positive : 0 < scale) :
    |1 + (e : ℝ) / scale - (h : ℝ) / scale| < 1 ↔
      e + 1 ≤ h ∧ h ≤ e + 2 * scale - 1 := by
  have hs : 0 < (scale : ℝ) := by exact_mod_cast positive
  rw [excitationInhibition_contracts_iff, div_lt_div_iff_of_pos_right hs]
  have upper : (h : ℝ) / scale < (e : ℝ) / scale + 2 ↔ h < e + 2 * scale := by
    rw [div_lt_iff₀ hs]
    have rewrite : ((e : ℝ) / scale + 2) * scale = (e : ℝ) + 2 * scale := by
      field_simp [hs.ne']
    rw [rewrite]
    exact_mod_cast Iff.rfl
  rw [upper]
  have lower : (e : ℝ) < h ↔ e < h := by exact_mod_cast Iff.rfl
  rw [lower]
  omega

end NERVA.Token
