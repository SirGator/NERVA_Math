import Mathlib.Order.Monotone.Basic

/-!
What a sparse sweep of network size or lesson count can establish.

A score counts hits on the same held-out items for one fixed condition.
No assumption of monotone learning is built into these definitions.
The counts 28 and 24 below illustrate the protocols, not fitted data.
-/
namespace Research.LearningThreshold

/-- All hits arrive together at one setting. -/
def abrupt (k hits n : Nat) : Nat := if n < k then 0 else hits

/-- The first success is immediately after lo. Each step adds at most one hit. -/
def gradual (lo hits n : Nat) : Nat := min hits (n - lo)

theorem ordered (lo k hits : Nat) :
    Monotone (abrupt k hits) ∧ Monotone (gradual lo hits) := by
  constructor
  · intro x y le
    unfold abrupt
    split <;> split <;> omega
  · intro x y le
    unfold gradual
    omega

theorem single_increment (lo hits n : Nat) :
    gradual lo hits (n+1) ≤ gradual lo hits n + 1 := by
  unfold gradual
  omega

/-- Equal endpoint counts imply a flat interval only under an additional
order hypothesis. Even then the identities of the successful items can vary. -/
theorem plateau (score : Nat → Nat) (orderedScore : Monotone score)
    {a b : Nat} (same : score a = score b) :
    ∀ n, a ≤ n → n ≤ b → score n = score a := by
  intro n left right
  exact Nat.le_antisymm ((orderedScore right).trans same.ge) (orderedScore left)

/-- Without the order hypothesis every omitted setting could be a unique
peak even if every measured score is equal. -/
theorem missed_peak (probes : Nat → Prop) {k base top : Nat}
    (missing : ¬probes k) (higher : base < top) :
    ∃ score : Nat → Nat, (∀ n, probes n → score n = base) ∧
      score k = top ∧ (∀ n, n ≠ k → score n < score k) := by
  refine ⟨fun n => if n = k then top else base, ?_, by simp, ?_⟩
  · intro n hn
    have ne : n ≠ k := fun eq => missing (eq ▸ hn)
    simp [ne]
  · intro n ne
    simp [ne, higher]

/-- Every possible jump location in a sufficiently wide unobserved gap is
compatible with exactly the same samples as a gradual increase. Both scores
are monotone, so monotonicity alone cannot distinguish these mechanisms. -/
theorem hidden_jump {lo hi hits k : Nat} (probes : Nat → Prop)
    (gap : ∀ n, probes n → n ≤ lo ∨ hi ≤ n)
    (room : lo + hits ≤ hi) (left : lo < k) (right : k ≤ hi) :
    ∀ n, probes n → abrupt k hits n = gradual lo hits n := by
  intro n hn
  specialize gap n hn
  unfold abrupt gradual
  split <;> omega

/-- The two explanations give different measurements immediately after lo.
This compares two specified shapes, not all possible interpolations. -/
theorem separate {hits : Nat} (many : 2 ≤ hits) (lo k : Nat) :
    abrupt k hits (lo+1) ≠ gradual lo hits (lo+1) := by
  unfold abrupt gradual
  split <;> omega

/-- E9b grid of *additional* processing cells. This example is synthetic.
A 28-hit rise from 256 to 1024 could occur at any of 768 places. -/
def grid (n : Nat) : Prop := n = 0 ∨ n = 256 ∨ n = 1024 ∨ n = 4096 ∨ n = 16384

example {k : Nat} (low : 256 < k) (high : k ≤ 1024) :
    (∀ n, grid n → abrupt k 28 n = gradual 256 28 n) ∧
    abrupt k 28 257 ≠ gradual 256 28 257 := by
  exact ⟨hidden_jump (hi := 1024) grid (by unfold grid; omega) (by decide) low high,
    separate (by decide) 256 k⟩

/-- A sharp increase really is forced somewhere if the observed gain
exceeds the sum of all allowed per-step gains. This also covers scores
that sometimes decrease. -/
theorem forced_step (score : Nat → Nat) (lo width cap : Nat)
    (gain : score lo + width * cap < score (lo+width)) :
    ∃ n, lo ≤ n ∧ n < lo + width ∧ score n + cap < score (n+1) := by
  induction width with
  | zero => simp at gain
  | succ w ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc] at gain
    by_cases h : score lo + w * cap < score (lo+w)
    · obtain ⟨n, low, high, jump⟩ := ih h
      exact ⟨n, low, by omega, jump⟩
    · exact ⟨lo+w, by omega, by omega, by omega⟩

/-- A passing setting followed by a failure rules out any permanent
threshold on that axis under precisely the same evaluation protocol. -/
theorem reversal (score : Nat → Nat) {a b target : Nat}
    (later : a < b) (pass : target ≤ score a) (fail : score b < target) :
    ¬ ∃ k : Nat, ∀ n, target ≤ score n ↔ k ≤ n := by
  rintro ⟨k, hk⟩
  exact (Nat.not_le_of_lt fail) ((hk b).mpr (Nat.le_trans ((hk a).mp pass) later.le))

/-- If a single permanent cutoff is an explicit hypothesis, a failed and
a passed test enclose it. Halving the candidate interval is then valid.
No such conclusion is inferred from a temporary peak. -/
theorem bisect (pass : Nat → Prop) {lo hi k : Nat}
    (cut : ∀ n, pass n ↔ k ≤ n) (low : ¬pass lo) (high : pass hi) :
    let mid := (lo+hi)/2
    (pass mid → lo < k ∧ k ≤ mid ∧ mid-lo ≤ (hi-lo+1)/2) ∧
    (¬pass mid → mid < k ∧ k ≤ hi ∧ hi-mid ≤ (hi-lo+1)/2) := by
  dsimp
  simp only [cut] at low high ⊢
  omega

end Research.LearningThreshold
