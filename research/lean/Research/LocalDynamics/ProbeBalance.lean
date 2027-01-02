module

public import Mathlib

@[expose] public section

/-! E-38. Accumulated evidence for a single open prediction contact.
Each input is the combined score of two completed, balanced blocks.
The first strictly positive balance ends the trial. -/
namespace Research.LocalDynamics.ProbeBalance

def step (prior score : ℤ) : ℤ := prior + score - 4

/-- The unrestricted sum is used to inspect prefixes up to the first crossing. -/
def balance (scores : List ℤ) : ℤ := scores.foldl step 0

def staysOpen (scores : List ℤ) : Prop :=
  ∀ front suffix, scores = front ++ suffix → balance front ≤ 0

theorem first_pair (score : ℤ) : 0 < balance [score] ↔ 5 ≤ score := by
  simp only [balance, List.foldl_cons, List.foldl_nil, step]
  omega

theorem step_bounds (prior : ℤ) {score : ℤ} (valid : score ∈ Set.Icc (-8) 8) :
    prior - 12 ≤ step prior score ∧ step prior score ≤ prior + 4 := by
  obtain ⟨lo, hi⟩ := valid
  unfold step
  omega

theorem fold_eq (scores : List ℤ) (prior : ℤ) :
    scores.foldl step prior = prior + scores.sum - 4 * (scores.length : ℤ) := by
  induction scores generalizing prior with
  | nil => simp
  | cons s rest ih =>
      rw [List.foldl_cons, ih, List.sum_cons, List.length_cons]
      unfold step
      push_cast
      omega

theorem balance_eq (scores : List ℤ) :
    balance scores = scores.sum - 4 * (scores.length : ℤ) := by
  simp only [balance, fold_eq, zero_add]

private theorem sum_bound {scores : List ℤ} {cap : ℤ} (limit : ∀ s ∈ scores, s ≤ cap) :
    scores.sum ≤ cap * (scores.length : ℤ) := by
  induction scores with
  | nil => simp
  | cons s rest ih =>
      have h := limit s (by simp)
      have tail := ih (fun x mem => limit x (List.mem_cons_of_mem _ mem))
      rw [List.sum_cons, List.length_cons, Nat.cast_succ, mul_add, mul_one]
      omega

/-- The bound on a replayed pair is sufficient even for an arbitrarily
long sequence of different such pairs. -/
theorem no_crossing {scores : List ℤ} (bounded : ∀ s ∈ scores, s ≤ 4) :
    staysOpen scores := by
  intro front suffix eq
  have limit : ∀ s ∈ front, s ≤ 4 := by
    intro s mem
    apply bounded s
    rw [eq]
    exact List.mem_append_left _ mem
  rw [balance_eq]
  exact sub_nonpos.mpr (sum_bound limit)

/-- No sequence of valid observations can repay a silent history faster
than perfect returns. The accumulated penalty has no uniform recovery time. -/
theorem recovery_delay (k : ℕ) {later : List ℤ} (valid : ∀ s ∈ later, s ≤ 8)
    (confirmed : 0 < balance (List.replicate k 0 ++ later)) : k < later.length := by
  have limit := sum_bound valid
  simp [balance_eq, List.sum_replicate] at confirmed
  omega

/-- Each silent pair loses exactly as much evidence as a perfect one restores. -/
theorem recovery_balance (silent perfect : ℕ) :
    balance (List.replicate silent 0 ++ List.replicate perfect 8) =
      4 * (perfect : ℤ) - 4 * (silent : ℤ) := by
  simp [balance_eq, List.sum_replicate]
  ring

theorem recovery_iff (silent perfect : ℕ) :
    0 < balance (List.replicate silent 0 ++ List.replicate perfect 8) ↔
      silent < perfect := by
  rw [recovery_balance]
  omega

theorem first_recovery (k : ℕ) :
    (∀ n ≤ k, balance (List.replicate k 0 ++ List.replicate n 8) ≤ 0) ∧
    balance (List.replicate k 0 ++ List.replicate (k + 1) 8) = 4 := by
  constructor
  · intro n hn
    rw [recovery_balance]
    omega
  · rw [recovery_balance]
    omega

/-- Two competing contacts share at most eight unique hits in a pair. -/
theorem unique_crossing {xPrior yPrior sx sy : ℤ} (xOpen : xPrior ≤ 0) (yOpen : yPrior ≤ 0)
    (budget : sx + sy ≤ 8) :
    ¬(0 < step xPrior sx ∧ 0 < step yPrior sy) := by
  unfold step
  omega

end Research.LocalDynamics.ProbeBalance
