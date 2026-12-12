import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Group.Int

/-! H117. Four matched counterfactuals of one tick. The fixed background x
includes memory and inhibition. K and V are the contributions of the copy
and the changing visual input. The ordered additive model uses a common
threshold and a fixed refractory gate. It does not assert exact additivity
of any floating-point implementation or independence across later ticks. -/
namespace Research.TerminalCoincidence

variable {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

def spike (blocked : Bool) (θ z : G) : Bool :=
  if blocked then false else decide (θ ≤ z)

def onlyTogether (blocked : Bool) (θ x K V : G) : Prop :=
  spike blocked θ x = false ∧
  spike blocked θ (x + K) = false ∧
  spike blocked θ (x + V) = false ∧
  spike blocked θ (x + V + K) = true

variable {blocked : Bool} {θ x K V : G}

/-- Each single contribution misses the residual threshold. The joint
contribution reaches it. Equality at the joint threshold is sufficient. -/
theorem criterion (hk : 0 ≤ K) :
    onlyTogether blocked θ x K V ↔
    blocked = false ∧ max K V < θ - x ∧ θ - x ≤ V + K := by
  rw [max_lt_iff]
  cases blocked
  · simp only [onlyTogether, spike, Bool.false_eq_true, ite_false, decide_eq_false_iff_not,
      decide_eq_true_eq, not_le, lt_sub_iff_add_lt', sub_le_iff_le_add',
      true_and, ← add_assoc]
    exact ⟨fun h => ⟨⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩,
      fun h => ⟨lt_of_le_of_lt (le_add_of_nonneg_right hk) h.1.1,h.1.1,h.1.2,h.2⟩⟩
  · simp [onlyTogether, spike]

/-- At fixed copy strength, the effective interval for V is half open. -/
theorem band (hk : 0 ≤ K) :
    onlyTogether blocked θ x K V ↔
      blocked = false ∧ K < θ - x ∧ θ - x - K ≤ V ∧ V < θ - x := by
  rw [criterion hk, max_lt_iff, ← sub_le_iff_le_add]
  exact ⟨fun h => ⟨h.1,h.2.1.1,h.2.2,h.2.1.2⟩,
    fun h => ⟨h.1,⟨h.2.1,h.2.2.2⟩,h.2.2.1⟩⟩

theorem positive (hk : 0 ≤ K) (h : onlyTogether blocked θ x K V) : 0 < K ∧ 0 < V := by
  obtain ⟨_,small,joint⟩ := (criterion hk).mp h
  obtain ⟨k,v⟩ := max_lt_iff.mp small
  exact ⟨lt_of_not_ge fun kn => (not_le_of_gt v) (joint.trans (add_le_of_nonpos_right kn)),
    lt_of_not_ge fun vn => (not_le_of_gt k) (joint.trans (add_le_of_nonpos_left vn))⟩

/-- Raising V far enough removes the need for the copy, while preserving
the joint spike. The stronger response is no longer joint-only. -/
theorem stronger (hk : 0 ≤ K) (h : onlyTogether blocked θ x K V)
    {W : G} (large : θ - x ≤ W) :
    V < W ∧ spike blocked θ (x + W) = true ∧ spike blocked θ (x + W + K) = true ∧
    ¬onlyTogether blocked θ x K W := by
  obtain ⟨openGate,_,_,small⟩ := (band hk).mp h
  have fire := sub_le_iff_le_add'.mp large
  have joint := fire.trans (le_add_of_nonneg_right hk)
  exact ⟨small.trans_le large, by simp [spike,openGate,fire],
    by simp [spike,openGate,joint], fun bad => (not_le_of_gt ((band hk).mp bad).2.2.2) large⟩

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
private theorem downward {z : G} (le : x ≤ z) (quiet : spike blocked θ z = false) :
    spike blocked θ x = false := by
  cases blocked
  · simp [spike] at quiet ⊢
    exact lt_of_le_of_lt le quiet
  · simp [spike]

/-- Under nonnegative additions, removing either contribution separately
changes the joint spike exactly in the joint-only regime. -/
theorem omissions (hk : 0 ≤ K) (hv : 0 ≤ V) :
    (spike blocked θ (x + V + K) ≠ spike blocked θ (x + K) ∧
     spike blocked θ (x + V + K) ≠ spike blocked θ (x + V)) ↔
    onlyTogether blocked θ x K V := by
  constructor
  · intro diff
    have joint : spike blocked θ (x + V + K) = true := by
      cases h : spike blocked θ (x + V + K) with
      | true => rfl
      | false =>
        have le : x + K ≤ x + V + K := add_le_add_left (le_add_of_nonneg_right hv) K
        exact False.elim (diff.1 (h.trans (downward le h).symm))
    have noK := Bool.eq_false_iff.mpr (fun yes => diff.2 (joint.trans yes.symm))
    have noV := Bool.eq_false_iff.mpr (fun yes => diff.1 (joint.trans yes.symm))
    exact ⟨downward (le_add_of_nonneg_right hk) noV, noV, noK, joint⟩
  · rintro ⟨_,noV,noK,joint⟩
    simp [joint,noV,noK]

variable {State Pre Out : Type}

/-- An observable output of a deterministic local update. The old
weights, clocks and eligible presynaptic arrivals must be matched. -/
theorem update_needs_flip (update : State → Pre → Bool → Out) (s : State) (p : Pre)
    {a b : Bool} (diff : update s p a ≠ update s p b) : a ≠ b :=
  fun eq => diff (congrArg (update s p) eq)

/-- The extra requirement for BOTH omissions to alter this tick's update
is sensitivity to the postsynaptic spike at the exact matched inputs. -/
theorem local_effect (hk : 0 ≤ K) (hv : 0 ≤ V)
    (update : State → Pre → Bool → Out) (s : State) (p : Pre) :
    let read := fun z => update s p (spike blocked θ z)
    (read (x + V + K) ≠ read (x + K) ∧ read (x + V + K) ≠ read (x + V)) ↔
    onlyTogether blocked θ x K V ∧ update s p true ≠ update s p false := by
  dsimp only
  constructor
  · intro diff
    have regime := (omissions hk hv).mp
      ⟨update_needs_flip update s p diff.1, update_needs_flip update s p diff.2⟩
    exact ⟨regime, by simpa only [regime.2.2.2,regime.2.1] using diff.1⟩
  · rintro ⟨⟨_,noV,noK,joint⟩,sensitive⟩
    simp [noV,noK,joint,sensitive]

/-- A toy bounded potentiation rule reports the same weight at its
ceiling even when the spike changes. Traces could still change. -/
theorem saturated :
    let clipped := fun (weight : Nat) (eligible post : Bool) =>
      if eligible && post then min 2 (weight+1) else weight
    onlyTogether false (3 : Int) 0 1 2 ∧ ¬onlyTogether false (3 : Int) 0 1 3 ∧
    clipped 2 true true = clipped 2 true false := by
  unfold onlyTogether
  decide

end Research.TerminalCoincidence
