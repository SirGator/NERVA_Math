import Research.Model.PlasticMemory

/-! Fixed context. For each possible value of a panel, the motor
projection receives the absolute contrast of the two response weights.
No actual hidden value occurs in this calculation. -/
namespace Research.PlasticFocus

def salience (contrast : Fin 8 → ℚ) : ℚ := ∑ i, |contrast i|

/-- A balanced single presentation with a constant magnitude leaves
no way to prefer one panel on this criterion. -/
theorem first_tie (a b : Fin 8 → ℚ) (m : ℚ)
    (ha : ∀ i, |a i| = m) (hb : ∀ i, |b i| = m) :
    salience a = salience b := by
  unfold salience
  exact Finset.sum_congr rfl fun i _ => (ha i).trans (hb i).symm

theorem strict_choice (a b : Fin 8 → ℚ)
    (dominates : ∀ i, |b i| ≤ |a i|) (one : ∃ i, |b i| < |a i|) :
    salience b < salience a := by
  obtain ⟨i,hi⟩ := one
  exact Finset.sum_lt_sum (fun j _ => dominates j) ⟨i,Finset.mem_univ _,hi⟩

/-- Pointwise error at most e on eight values for one motor. -/
theorem salience_error (a b : Fin 8 → ℚ) (e : ℚ)
    (error : ∀ i, |b i| ≤ |a i| + e) :
    salience b ≤ salience a + 8*e := by
  unfold salience
  calc
    ∑ i, |b i| ≤ ∑ i, (|a i| + e) := Finset.sum_le_sum fun i _ => error i
    _ = _ := by simp [Finset.sum_add_distrib]

theorem robust_choice (a b a' b' : Fin 8 → ℚ) (e : ℚ)
    (margin : 16*e < salience a - salience b)
    (left : ∀ i, |a i| ≤ |a' i| + e)
    (right : ∀ i, |b' i| ≤ |b i| + e) :
    salience b' < salience a' := by
  linarith [salience_error a' a e left, salience_error b b' e right]

/-- An arbitrary contrast sequence and its sign reversal yield equal
salience even though their predictions point in opposite directions. -/
theorem reversal_invisible (a : Fin 8 → ℚ) :
    salience (fun i => -a i) = salience a := by
  simp [salience]

#print axioms first_tie
#print axioms strict_choice
#print axioms salience_error
#print axioms robust_choice
#print axioms reversal_invisible

end Research.PlasticFocus
