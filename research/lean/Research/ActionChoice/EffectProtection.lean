module

public import Research.ActionChoice.ArrivalLearning

@[expose] public section

/-! One inhibitory contact. Only completed local observations enter the
weight fold. The reserve model considers consecutive missing observations
after the last delivered effect, with no further credit renewal. -/
namespace Research.ActionChoice.EffectProtection

noncomputable section

def shiftedWeight (floor cap start : ℝ) (commits : List ℝ) : ℝ :=
  floor + ArrivalLearning.weight (cap - floor) (start - floor) commits

theorem stays_bounded {floor cap start : ℝ} (initial : start ∈ Set.Icc floor cap)
    (commits : List ℝ) : shiftedWeight floor cap start commits ∈ Set.Icc floor cap := by
  have normalized : start - floor ∈ Set.Icc 0 (cap - floor) :=
    ⟨sub_nonneg.mpr initial.1, sub_le_sub_right initial.2 _⟩
  have bounds := ArrivalLearning.stays_bounded normalized commits
  exact ⟨by unfold shiftedWeight; linarith [bounds.1],
    by unfold shiftedWeight; linarith [bounds.2]⟩

/-- Positive effect-driven depression can leave any threshold above the
floor, independent of the gain used for missing observations. -/
theorem below_after_effects {floor cap start loss threshold : ℝ}
    (initial : start ∈ Set.Icc floor cap) (decrement : 0 ≤ loss)
    (aboveFloor : floor < threshold) (n : ℕ) :
    shiftedWeight floor cap start (List.replicate n (-loss)) < threshold ↔
      start - threshold < (n : ℝ) * loss := by
  have normalized : start - floor ∈ Set.Icc 0 (cap - floor) :=
    ⟨sub_nonneg.mpr initial.1, sub_le_sub_right initial.2 _⟩
  calc
    shiftedWeight floor cap start (List.replicate n (-loss)) < threshold ↔
        ArrivalLearning.weight (cap - floor) (start - floor) (List.replicate n (-loss)) <
          threshold - floor := by unfold shiftedWeight; constructor <;> intro h <;> linarith
    _ ↔ start - threshold < (n : ℝ) * loss := by
      rw [ArrivalLearning.below_after_unconfirmed normalized decrement (sub_pos.mpr aboveFloor)]
      constructor <;> intro h <;> linarith

/-- With the last delivered effect fixed, a fresh missing observation
spends one credit. Expiration or an empty reserve exposes the gain. -/
def missDeltas (last ttl : ℕ) (gain : ℝ) (credit : ℕ) : List ℕ → List ℝ
  | [] => []
  | copy :: rest =>
    if 0 < credit ∧ last ≤ copy ∧ copy < last + ttl then
      0 :: missDeltas last ttl gain (credit - 1) rest
    else gain :: missDeltas last ttl gain 0 rest

private theorem no_credit (last ttl : ℕ) (gain : ℝ) (copies : List ℕ) :
    missDeltas last ttl gain 0 copies = List.replicate copies.length gain := by
  induction copies with
  | nil => rfl
  | cons copy rest ih => simp [missDeltas, ih, List.replicate_succ]

/-- At most one missing update is shielded per credit. After a prefix
at least as long as the initial reserve, every later miss adds gain. -/
theorem unshielded_after_credit (last ttl : ℕ) (gain : ℝ) {credit : ℕ}
    (earlier tail : List ℕ) (enough : credit ≤ earlier.length) :
    missDeltas last ttl gain credit (earlier ++ tail) =
      missDeltas last ttl gain credit earlier ++ List.replicate tail.length gain := by
  induction earlier generalizing credit with
  | nil =>
    have empty : credit = 0 := by simpa using enough
    subst credit
    simpa [missDeltas] using no_credit last ttl gain tail
  | cons copy rest ih =>
    by_cases fresh : 0 < credit ∧ last ≤ copy ∧ copy < last + ttl
    · simp only [List.cons_append, missDeltas, ite_eq_left fresh]
      rw [ih (by simp only [List.length_cons] at enough; omega)]
    · simp only [List.cons_append, missDeltas, ite_eq_right fresh]
      rw [ih (Nat.zero_le _)]

/-- A copy at the deadline already expires the reserve. Without a new
effect, all updates beginning at this copy are unshielded. -/
theorem unshielded_at_expiry {last ttl copy : ℕ} (gain : ℝ) (credit : ℕ)
    (tail : List ℕ) (expired : last + ttl ≤ copy) :
    missDeltas last ttl gain credit (copy :: tail) =
      gain :: List.replicate tail.length gain := by
  simp [missDeltas, not_lt.mpr expired, no_credit]

/-- Consecutive misses can recover a scalar brake threshold after at most
the credit-consuming prefix plus a tail sufficient even from the floor. -/
theorem above_after_misses {floor cap start gain threshold : ℝ} {last ttl credit : ℕ}
    (initial : start ∈ Set.Icc floor cap) (increment : 0 ≤ gain) (belowCap : threshold ≤ cap)
    (earlier tail : List ℕ) (exhausted : credit ≤ earlier.length)
    (enough : threshold - floor ≤ (tail.length : ℝ) * gain) :
    threshold ≤ shiftedWeight floor cap start
      (missDeltas last ttl gain credit (earlier ++ tail)) := by
  rw [unshielded_after_credit last ttl gain earlier tail exhausted, shiftedWeight]
  let prefixWeight := ArrivalLearning.weight (cap - floor) (start - floor)
    (missDeltas last ttl gain credit earlier)
  have normalized : start - floor ∈ Set.Icc 0 (cap - floor) :=
    ⟨sub_nonneg.mpr initial.1, sub_le_sub_right initial.2 _⟩
  have bounds : prefixWeight ∈ Set.Icc 0 (cap - floor) :=
    ArrivalLearning.stays_bounded normalized _
  have append : ArrivalLearning.weight (cap - floor) (start - floor)
      (missDeltas last ttl gain credit earlier ++ List.replicate tail.length gain) =
      ArrivalLearning.weight (cap - floor) prefixWeight (List.replicate tail.length gain) := by
    simp [prefixWeight, ArrivalLearning.weight]
  rw [append, ArrivalLearning.confirmed bounds increment]
  have margin : threshold - floor ≤ min (cap - floor) (prefixWeight + (tail.length : ℝ) * gain) :=
    le_min (sub_le_sub_right belowCap _) (by linarith [bounds.1])
  linarith

/-- A start-independent sufficient horizon is the reserve plus the natural
ceiling of the target margin from the floor divided by one missing gain. -/
theorem finite_return_horizon {floor cap start gain threshold : ℝ} {last ttl credit : ℕ}
    (initial : start ∈ Set.Icc floor cap) (increment : 0 < gain) (belowCap : threshold ≤ cap)
    (earlier tail : List ℕ) (exhausted : credit ≤ earlier.length)
    (enough : Nat.ceil ((threshold - floor) / gain) ≤ tail.length) :
    threshold ≤ shiftedWeight floor cap start
      (missDeltas last ttl gain credit (earlier ++ tail)) := by
  have enoughReal : (Nat.ceil ((threshold - floor) / gain) : ℝ) ≤ tail.length :=
    by exact_mod_cast enough
  exact above_after_misses initial increment.le belowCap earlier tail exhausted
    ((div_le_iff₀ increment).mp ((Nat.le_ceil _).trans enoughReal))

/-- One effect and one miss use the strong arm's deltas. Lower clipping
discards part of the depression only when it is applied first. -/
theorem asymmetric_order_matters :
    shiftedWeight 0.02 1.10 0.02 [0.20, -0.40] = 0.02 ∧
      shiftedWeight 0.02 1.10 0.02 [-0.40, 0.20] = 0.22 := by
  norm_num [shiftedWeight, ArrivalLearning.weight, ArrivalLearning.clip, min_def, max_def]

/-- A local memory, including any reserve, cannot give opposite brake
decisions for two contexts with identical delivered histories. -/
theorem aliased_no_selective_brake {Context History : Type*} (observed : Context → History)
    (weight : History → ℝ) {useful ineffective : Context} (same : observed useful = observed ineffective)
    (threshold : ℝ) :
    ¬ (weight (observed useful) < threshold ∧ threshold ≤ weight (observed ineffective)) := by
  intro opposed
  have blocked := opposed.2
  rw [← same] at blocked
  exact opposed.1.not_ge blocked

end

end Research.ActionChoice.EffectProtection
