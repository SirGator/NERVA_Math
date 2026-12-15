module

public import Research.AESM.MemoryProtection

@[expose] public section

/-! LR-0079. Local cumulative evidence with a cap, no forgetting in
the counter and no task information. A lease is a separate condition. -/
namespace Research.Regulation.Maturation

open AESM.MemoryProtection

def Develops (cap : ℕ) (level evidence : ℕ → ℕ) :=
  level 0 ≤ cap ∧ ∀ i, level (i+1) = min cap (level i + evidence i)

theorem cumulative {cap : ℕ} {m e : ℕ → ℕ} (rule : Develops cap m e) (n : ℕ) :
    m n = min cap (m 0 + ∑ i ∈ Finset.range n, e i) := by
  induction n with
  | zero => simpa using (min_eq_right rule.1).symm
  | succ n ih =>
    rw [rule.2,Finset.sum_range_succ]
    omega

theorem mature_iff {cap gate : ℕ} {m e : ℕ → ℕ} (rule : Develops cap m e) (n : ℕ) :
    gate ≤ m n ↔ gate ≤ cap ∧ gate ≤ m 0 + ∑ i ∈ Finset.range n, e i := by
  rw [cumulative rule,le_min_iff]

theorem no_regression {cap : ℕ} {m e : ℕ → ℕ} (rule : Develops cap m e) : Monotone m := by
  apply monotone_nat_of_le_succ
  intro n
  have x := (cumulative rule n).trans_le (min_le_left ..)
  rw [rule.2]
  omega

theorem same_age_different_stage (n : ℕ) (pos : 0 < n) :
    Develops n (fun _ => 0) (fun _ => 0) ∧ Develops n (fun i => min n i) (fun _ => 1) ∧
      0 < min n n := by
  simp only [Develops]
  exact ⟨⟨by omega,fun _ => by omega⟩,⟨by omega,fun _ => by omega⟩,by omega⟩

theorem protection_window {cap gate start : ℕ} {m e : ℕ → ℕ} (rule : Develops cap m e)
    (room : gate ≤ cap) (confirmed : gate ≤ m 0 + ∑ i ∈ Finset.range start, e i)
    {t : ℕ} (within : t < start + gate) (last idle : ℕ) :
    ¬ eligible start (m start) last idle t := by
  have h := (mature_iff rule start).mpr ⟨room,confirmed⟩
  exact lease_shields (by omega)

end Research.Regulation.Maturation
