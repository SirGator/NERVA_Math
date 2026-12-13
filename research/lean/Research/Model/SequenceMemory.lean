import Research.Model.FastMemory

/-! Locally gated word-addressed memory with a missing-binding signal.
The finite coordinates and gates are rational. Nothing here assumes
the sentence encoder has identified the intended word or the right role. -/
namespace Research.SequenceMemory

variable {α : Type} [Fintype α]

abbrev Store (α : Type) := α → α → ℚ

def mass (x : α → ℚ) : ℚ := ∑ i, x i
def positive (x : α → ℚ) : Prop := ∀ i, 0 ≤ x i
def valid (m : Store α) : Prop := ∀ i, positive (m i) ∧ mass (m i) ≤ 1

def readOnce (x : α → ℚ) (m : Store α) (j : α) : ℚ := ∑ i, x i * m i j

/-- Move along the bound fraction and retain the terminal part at its address. -/
def follow (x : α → ℚ) (m : Store α) (j : α) : ℚ :=
  readOnce x m j + x j * (1 - mass (m j))

theorem read_total (x : α → ℚ) (m : Store α) :
    mass (readOnce x m) = ∑ i, x i * mass (m i) := by
  unfold readOnce mass
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem read_valid {x : α → ℚ} {m : Store α} (hx : positive x) (hm : valid m) :
    positive (readOnce x m) ∧ mass (readOnce x m) ≤ mass x := by
  constructor
  · intro j
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) ((hm i).1 j)
  · rw [read_total]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hx i) (hm i).2

theorem follow_preserves {x : α → ℚ} {m : Store α} (hx : positive x) (hm : valid m) :
    positive (follow x m) ∧ mass (follow x m) = mass x := by
  constructor
  · intro i
    exact add_nonneg ((read_valid hx hm).1 i)
      (mul_nonneg (hx i) (sub_nonneg.mpr (hm i).2))
  · unfold follow
    change (∑ j, (readOnce x m j + x j * (1 - mass (m j)))) = mass x
    rw [Finset.sum_add_distrib, show (∑ j, readOnce x m j) = _ from read_total x m,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

def mix (p : ℚ) (a b : α → ℚ) (i : α) : ℚ := p * a i + (1 - p) * b i

theorem mix_total (p : ℚ) (a b : α → ℚ) :
    mass (mix p a b) = p * mass a + (1-p) * mass b := by
  unfold mix mass
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

omit [Fintype α] in
theorem mix_positive {p : ℚ} {a b : α → ℚ} (lo : 0 ≤ p) (hi : p ≤ 1)
    (ha : positive a) (hb : positive b) : positive (mix p a b) := by
  exact fun i => add_nonneg (mul_nonneg lo (ha i)) (mul_nonneg (sub_nonneg.mpr hi) (hb i))

/-- The gate at each address is the product of key activity and the update rate. -/
def learn (m : Store α) (g v : α → ℚ) (s : ℚ) (i : α) : α → ℚ :=
  mix (g i) (mix s (follow v m) v) (m i)

theorem gated_write_valid {m : Store α} {g v : α → ℚ} {s : ℚ}
    (hm : valid m) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (hv : positive v)
    (one : mass v = 1) (hs : 0 ≤ s ∧ s ≤ 1) : valid (learn m g v s) := by
  intro i
  obtain ⟨pos,eq⟩ := follow_preserves hv hm
  constructor
  · exact mix_positive (hg i).1 (hg i).2 (mix_positive hs.1 hs.2 pos hv) (hm i).1
  · unfold learn
    rw [mix_total, mix_total, eq, one]
    linarith only [mul_le_of_le_one_right (sub_nonneg.mpr (hg i).2) (hm i).2]

/-- Every missing fraction is assigned to the learned fallback distribution.
Use one common address space, extending vectors by zeros as necessary. -/
def complete (y fallback : α → ℚ) (i : α) : ℚ :=
  y i + (1 - mass y) * fallback i

theorem completion_valid {y fallback : α → ℚ} (hy : positive y)
    (bound : mass y ≤ 1) (hf : positive fallback) (one : mass fallback = 1) :
    positive (complete y fallback) ∧ mass (complete y fallback) = 1 := by
  constructor
  · exact fun i => add_nonneg (hy i) (mul_nonneg (sub_nonneg.mpr bound) (hf i))
  · change (∑ i, (y i + (1 - mass y) * fallback i)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change mass y + (1 - mass y) * mass fallback = 1
    rw [one]
    ring

theorem second_read_complete {x fallback : α → ℚ} {m : Store α}
    (hm : valid m) (hx : positive x) (norm : mass x = 1)
    (hf : positive fallback) (one : mass fallback = 1) :
    let y := follow (readOnce x m) m
    positive (complete y fallback) ∧ mass (complete y fallback) = 1 := by
  obtain ⟨pos,bound⟩ := read_valid hx hm
  obtain ⟨pos',eq⟩ := follow_preserves pos hm
  exact completion_valid pos' (by rw [eq]; exact bound.trans_eq norm) hf one

/-- Saturating two valid fractional updates can reverse a choice.
At gate 3/5 the first label has mass 3/5. With a subsequent 2/5
write for a different label it falls below 2/5. The thresholded
controller instead writes the first label and skips the second. -/
theorem threshold_reversal :
    let a : ℚ := 3/5
    let b : ℚ := 2/5
    a > 1/2 ∧ b < 1/2 ∧ (1-b)*a < b ∧ (1-b)*a + b ≤ 1 := by
  norm_num

section Lexicon

variable {Word Vec Addr Out : Type}

/-- Adapting the input vectors leaves case-sensitive local addresses alone. -/
def extend (base : Word → Vec) (extra : Word → Option Vec) (w : Word) : Vec :=
  (extra w).getD (base w)

def encode (features : Word → Vec) (input : List (Word × Addr)) : List (Vec × Addr) :=
  input.map fun t => (features t.1, t.2)

/-- The reader sees the same entire token stream, including all copy addresses.
The function can represent any fixed deterministic rollout and stopping rule. -/
theorem lexical_retention (base : Word → Vec) (extra : Word → Option Vec)
    (predict : List (Vec × Addr) → Out) (input : List (Word × Addr))
    (fresh : ∀ t ∈ input, extra t.1 = none) :
    predict (encode (extend base extra) input) = predict (encode base input) := by
  apply congrArg predict
  apply List.map_congr_left
  intro t ht
  simp [extend, fresh t ht]

/-- An unseen verb may get its own copy address while the binding controller
still sees exactly the same encoded question and history. -/
theorem indistinguishable_roles (features : Word → Vec) (predict : List (Vec × Addr) → Out)
    (pre post : List (Word × Addr)) (a b : Word) (addr : Addr) (same : features a = features b)
    {u v : Out} (distinct : u ≠ v) :
    ¬ (predict (encode features (pre ++ (a,addr) :: post)) = u ∧
       predict (encode features (pre ++ (b,addr) :: post)) = v) := by
  apply FastMemory.collision (encode features) predict _ distinct
  simp [encode, same]

end Lexicon

section Reference

/-- Use the available fraction of a past mention and fall back to the local choice. -/
def refer (past here : α → ℚ) (p : ℚ) (i : α) : ℚ :=
  p * past i + (1 - p * mass past) * here i

theorem refer_valid {past here : α → ℚ} {p : ℚ} (old : positive past)
    (cap : mass past ≤ 1) (current : positive here) (unit : mass here = 1)
    (lo : 0 ≤ p) (hi : p ≤ 1) :
    positive (refer past here p) ∧ mass (refer past here p) = 1 := by
  constructor
  · intro i
    have h := (mul_le_of_le_one_right lo cap).trans hi
    exact add_nonneg (mul_nonneg lo (old i)) (mul_nonneg (sub_nonneg.mpr h) (current i))
  · change (∑ i, (p * past i + (1 - p * mass past) * here i)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change p * mass past + (1 - p * mass past) * mass here = 1
    rw [unit]
    ring

theorem save_valid {past pick : α → ℚ} {s : ℚ} (old : positive past)
    (cap : mass past ≤ 1) (current : positive pick) (unit : mass pick = 1)
    (lo : 0 ≤ s) (hi : s ≤ 1) :
    positive (mix s pick past) ∧ mass (mix s pick past) ≤ 1 := by
  refine ⟨mix_positive lo hi current old, ?_⟩
  rw [mix_total, unit]
  linarith only [mul_le_of_le_one_right (sub_nonneg.mpr hi) cap]

variable {A : Type} [DecidableEq A]

/-- A list of enabled discrete writes after the choice of key and value. -/
def replay (m : A → Option A) : List (A × A) → A → Option A
  | [] => m
  | (key, value) :: tail => replay (Function.update m key (some value)) tail

theorem absent_key_unchanged (m : A → Option A) (events : List (A × A)) (who : A)
    (absent : ∀ ev ∈ events, who ≠ ev.1) : replay m events who = m who := by
  induction events generalizing m with
  | nil => rfl
  | cons ev tail ih =>
    obtain ⟨key,value⟩ := ev
    have h : who ≠ key := absent (key,value) (by simp)
    rw [replay, ih _ (fun ev he => absent ev (List.mem_cons_of_mem _ he)),
      Function.update_of_ne h]

theorem reference_changes_only_key (m : A → Option A) (who place : A) :
    replay m [(who,place)] who = some place ∧
      ∀ third, third ≠ who → replay m [(who,place)] third = m third := by
  constructor
  · simp [replay]
  · intro third other
    simp [replay, other]

end Reference
end Research.SequenceMemory
