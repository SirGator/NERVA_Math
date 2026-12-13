import Research.Cognitive.Metacognition

/-! When is a second description useful? The first section is an observation
model for the existing G19, not a reconstruction of NERVA's training dynamics.
The remaining results concern finite queries and bounded changes of accuracy. -/
namespace Research.Clarification

section Visible
variable {I X : Type}

/-- An early observation has error 0 or 1. The separate internal question
can read only the code of the first observation. -/
def audit (err : I → Bool) (code : I → X) (flag : X → Bool) : System (I × Bool) where
  State := Unit
  initial := ()
  advance := fun _ _ => ()
  reading := fun o => if err o.1 then 1 else 0
  respond := fun _ o => if o.2 && flag (code o.1) then 1 else 0
  memory := fun _ _ => 0
  readout := fun _ => 0

def safeQuestions (err : I → Bool) (code : I → X) (flag : X → Bool) : Prop :=
  G19 (audit err code flag) {o | o.2 = false} (fun o => (o.1, true)) 0 1

theorem exact_flag (err : I → Bool) (code : I → X) (flag : X → Bool)
    (ok : ∃ i, err i = false) (bad : ∃ j, err j = true) :
    safeQuestions err code flag ↔ ∀ i, flag (code i) = err i := by
  obtain ⟨i, hi⟩ := ok
  obtain ⟨j, hj⟩ := bad
  have he (st : (audit err code flag).State) (k : I) :
      (audit err code flag).respond st (k,false) = 0 := rfl
  have hq (st : (audit err code flag).State) (k : I) :
      (audit err code flag).respond st (k,true) = if flag (code k) then 1 else 0 := rfl
  constructor
  · rintro ⟨_, _, st, _, _, _, all⟩ k
    have h := all (k,false) rfl
    cases h₁ : flag (code k) <;> cases h₂ : err k <;> first | rfl | norm_num [he,hq,audit,h₁,h₂] at h
  · intro h
    refine ⟨le_rfl, zero_lt_one, (audit err code flag).initial,
      System.reachable_initial _, ⟨(i,false), rfl, ?_⟩, ⟨(j,false), rfl, ?_⟩, ?_⟩
    · norm_num [he,audit,hi]
    · norm_num [he,audit,hj]
    · rintro ⟨k,t⟩ ht
      change t = false at ht
      subst t
      cases hk : err k <;> norm_num [he,hq,audit,h,hk]

theorem observable (err : I → Bool) (code : I → X)
    (ok : ∃ i, err i = false) (bad : ∃ j, err j = true) :
    (∃ flag, safeQuestions err code flag) ↔
      ∀ i j, code i = code j → err i = err j := by
  classical
  constructor
  · rintro ⟨flag, h⟩ i j e
    have eq := (exact_flag err code flag ok bad).mp h
    rw [← eq i, ← eq j, e]
  · intro h
    let flag := fun x => decide (∃ j, code j = x ∧ err j = true)
    refine ⟨flag, (exact_flag err code flag ok bad).mpr ?_⟩
    intro i
    cases hi : err i
    · have hnot : ¬∃ j, code j = code i ∧ err j = true := by
        rintro ⟨j, e, hj⟩
        rw [h j i e, hi] at hj
        contradiction
      simp [flag, hnot]
    · exact decide_eq_true (show ∃ j, code j = code i ∧ err j = true from ⟨i,rfl,hi⟩)

theorem identical_code (err : I → Bool) (code : I → X) (i j : I)
    (hi : err i = false) (hj : err j = true) (h : code i = code j) :
    ¬∃ flag, safeQuestions err code flag := by
  intro allowed
  have contra := (observable err code ⟨i,hi⟩ ⟨j,hj⟩).mp allowed i j h
  simp [hi,hj] at contra

theorem perfect_still_asks (err : I → Bool) (code : I → X) (flag : X → Bool)
    (ok : ∃ i, err i = false) (bad : ∃ j, err j = true)
    (h : safeQuestions err code flag) (s : Finset I) :
    s.filter (fun i => flag (code i)) = s.filter (fun i => err i) := by
  have eq := (exact_flag err code flag ok bad).mp h
  simp_rw [eq]

end Visible

section Utility

def val (correct : Bool) : ℚ := if correct then 1 else 0
def gain (before after : Bool) : ℚ := val after - val before

theorem events (a b : Bool) :
    gain a b = val (!a && b) - val (a && !b) := by
  cases a <;> cases b <;> norm_num [val,gain]

theorem risk_bound (a b : Bool) : gain a b ≤ val (!a) := by
  cases a <;> cases b <;> norm_num [val,gain]

theorem risk_insufficient :
    ∃ a b c d : Bool → Bool,
      (∑ i, val (!(a i))) > (∑ i, val (!(b i))) ∧
      (∑ i, gain (a i) (c i)) < (∑ i, gain (b i) (d i)) := by
  refine ⟨fun _ => false, id, fun _ => false, fun _ => true, ?_⟩
  norm_num [gain,val,Fintype.sum_bool]

theorem normalized_sign (good bad n prior : ℚ) (h : 0 < n + prior) :
    0 < good / (n + prior) - bad / (n + prior) ↔ bad < good := by
  rw [← sub_div, lt_div_iff₀ h, zero_mul, sub_pos]

theorem useful_only_after (a b : Bool) :
    0 < gain a b ↔ a = false ∧ b = true := by
  cases a <;> cases b <;> norm_num [gain,val]

theorem reliability_threshold (real wrong p : ℚ) (h : wrong < real) :
    0 < p * real + (1 - p) * wrong ↔ -wrong / (real - wrong) < p := by
  rw [div_lt_iff₀ (by linarith : 0 < real - wrong)]
  constructor <;> intro k <;> linarith

end Utility

section Policy
variable {I : Type} [DecidableEq I]

def score (s : Finset I) (a : I → Bool) : ℚ := ∑ i ∈ s, val (a i)
def revise (q : Finset I) (a b : I → Bool) (i : I) := if i ∈ q then b i else a i

theorem net (s q : Finset I) (hq : q ⊆ s) (a b : I → Bool) :
    score s (revise q a b) = score s a + ∑ i ∈ q, gain (a i) (b i) := by
  unfold score
  have f (i : I) : val (revise q a b i) =
      val (a i) + if i ∈ q then gain (a i) (b i) else 0 := by
    by_cases h : i ∈ q <;> simp [h,revise,gain]
  simp_rw [f]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  have e : s.filter (fun i => i ∈ q) = q := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hq h, h⟩⟩
  rw [e]

theorem repair_limit (s q : Finset I) (hq : q ⊆ s) (a b : I → Bool) :
    score s (revise q a b) ≤ score s a + score q (fun i => !(a i)) := by
  rw [net s q hq]
  exact add_le_add_right (Finset.sum_le_sum (fun i _ => risk_bound (a i) (b i))) _

theorem repeated (s q : Finset I) (a : I → Bool) :
    score s (revise q a a) = score s a := by
  simp [score,revise]

theorem one_more (s q : Finset I) (hq : q ⊆ s) {i : I} (hi : i ∈ s) (fresh : i ∉ q)
    (a b : I → Bool) :
    score s (revise (insert i q) a b) = score s (revise q a b) + gain (a i) (b i) := by
  rw [net s _ (Finset.insert_subset hi hq), net s q hq, Finset.sum_insert fresh]
  ring

theorem guarding (s q keep : Finset I) (hq : q ⊆ s) (hk : keep ⊆ q) (a b : I → Bool) :
    score s (revise q a b) = score s (revise keep a b) +
      ∑ i ∈ q \ keep, gain (a i) (b i) := by
  rw [net s q hq,net s keep (hk.trans hq),← Finset.sum_sdiff hk (f := fun i => gain (a i) (b i))]
  ring

theorem same_cost (chosen other : Finset I) (cost : chosen.card = other.card)
    (d : I → ℚ) (cut : ℚ)
    (high : ∀ i ∈ chosen \ other, cut ≤ d i)
    (low : ∀ i ∈ other \ chosen, d i ≤ cut) :
    ∑ i ∈ other, d i ≤ ∑ i ∈ chosen, d i := by
  have c : (other \ chosen).card = (chosen \ other).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm, cost]
  have h₁ := Finset.sum_le_sum low
  have h₂ := Finset.sum_le_sum high
  simp only [Finset.sum_const, nsmul_eq_mul] at h₁ h₂
  rw [c] at h₁
  have f := Finset.sum_sdiff (show other ∩ chosen ⊆ other from Finset.inter_subset_left) (f := d)
  have g := Finset.sum_sdiff (show other ∩ chosen ⊆ chosen from Finset.inter_subset_right) (f := d)
  have e : other \ (other ∩ chosen) = other \ chosen := by ext; simp
  have j : chosen \ (other ∩ chosen) = chosen \ other := by ext; simp
  rw [e] at f
  rw [j] at g
  linarith

theorem proxy_regret (chosen other : Finset I) (cost : chosen.card = other.card)
    (d estimate : I → ℚ) (cut ε : ℚ)
    (high : ∀ i ∈ chosen \ other, cut ≤ estimate i)
    (low : ∀ i ∈ other \ chosen, estimate i ≤ cut)
    (a : ∀ i ∈ chosen, estimate i - ε ≤ d i)
    (b : ∀ i ∈ other, d i ≤ estimate i + ε) :
    ∑ i ∈ other, d i ≤ (∑ i ∈ chosen, d i) + 2 * chosen.card * ε := by
  have h₁ := Finset.sum_le_sum a
  have h₂ := Finset.sum_le_sum b
  rw [Finset.sum_sub_distrib, Finset.sum_const,nsmul_eq_mul] at h₁
  rw [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul,← cost] at h₂
  have h := same_cost chosen other cost estimate cut high low
  linarith

theorem perfect_can_waste :
    let a : Bool → Bool := fun i => i
    let b : Bool → Bool := fun _ => false
    score Finset.univ (revise {false} a b) = score Finset.univ a ∧
    score Finset.univ (revise {true} a b) < score Finset.univ a := by
  norm_num [score,revise,val,Fintype.sum_bool]

end Policy

section Association
theorem no_contrast (n r : ℚ) (hn : 0 < n) :
    max 0 (r - n * r / n) = 0 := by
  rw [mul_div_cancel_left₀ _ (ne_of_gt hn)]
  norm_num

theorem above_chance (n a b both : ℚ) (hn : 0 < n) :
    0 < max 0 (both - a*b/n) ↔ a*b < both*n := by
  rw [lt_max_iff, or_iff_right (lt_irrefl _), sub_pos, div_lt_iff₀ hn]

end Association

section Capacity

variable {I X C : Type} [DecidableEq X] [DecidableEq C]

/-- Number of rows of this key and class. Rational form for the ranking lemma. -/
def frequency (s : Finset I) (code : I → X) (label : I → C) (x : X) (c : C) : ℚ :=
  ∑ i ∈ s, if code i = x ∧ label i = c then 1 else 0

/-- A missing key abstains. There is one class per occupied key. -/
def recallCount (s : Finset I) (code : I → X) (label : I → C)
    (keys : Finset X) (answer : X → C) : ℚ :=
  ∑ i ∈ s, if code i ∈ keys ∧ label i = answer (code i) then 1 else 0

theorem group_recall (s : Finset I) (code : I → X) (label : I → C)
    (keys : Finset X) (answer : X → C) :
    recallCount s code label keys answer =
      ∑ x ∈ keys, frequency s code label x (answer x) := by
  unfold recallCount frequency
  rw [Finset.sum_comm (s := keys)]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : code i ∈ keys
  · rw [Finset.sum_eq_single_of_mem (code i) h]
    · simp [h]
    · intro b _ hb
      simp [Ne.symm hb]
  · have zero : ∀ b ∈ keys, code i ≠ b := fun b hb eq => h (eq.symm ▸ hb)
    rw [Finset.sum_eq_zero (fun b hb => by simp [zero b hb])]
    simp [h]

theorem modal_exists [Fintype C] [Nonempty C] (s : Finset I) (code : I → X)
    (label : I → C) : ∃ best : X → C, ∀ x c,
      frequency s code label x c ≤ frequency s code label x (best x) := by
  choose best _ upper using fun x =>
    Finset.exists_max_image Finset.univ (frequency s code label x) Finset.univ_nonempty
  exact ⟨best, fun x c => upper x c (Finset.mem_univ c)⟩

theorem optimal_keys (s : Finset I) (code : I → X) (label : I → C)
    (chosen other : Finset X) (cost : chosen.card = other.card)
    (best answer : X → C) (cut : ℚ)
    (modal : ∀ x c, frequency s code label x c ≤ frequency s code label x (best x))
    (high : ∀ x ∈ chosen \ other, cut ≤ frequency s code label x (best x))
    (low : ∀ x ∈ other \ chosen, frequency s code label x (best x) ≤ cut) :
    recallCount s code label other answer ≤ recallCount s code label chosen best := by
  rw [group_recall, group_recall]
  exact le_trans (Finset.sum_le_sum (fun x _ => modal x (answer x)))
    (same_cost chosen other cost (fun x => frequency s code label x (best x)) cut high low)

theorem duplicate_frequency (s : Finset I) (code : I → X) (label : I → C)
    (x : X) (c : C) :
    frequency s (fun i => (code i, code i)) label (x,x) c =
      frequency s code label x c := by
  simp [frequency]

omit [DecidableEq C] in
theorem exact_recall_iff [Nonempty C] (s : Finset I) (code : I → X)
    (label : I → C) (capacity : ℕ) :
    (∃ (keys : Finset X) (answer : X → C), keys.card ≤ capacity ∧
      ∀ i ∈ s, code i ∈ keys ∧ label i = answer (code i)) ↔
    (s.image code).card ≤ capacity ∧
      ∀ i ∈ s, ∀ j ∈ s, code i = code j → label i = label j := by
  classical
  constructor
  · rintro ⟨keys, answer, hk, h⟩
    refine ⟨le_trans (Finset.card_le_card ?_) hk, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (h i hi).1
    · intro i hi j hj eq
      rw [(h i hi).2, (h j hj).2, eq]
  · rintro ⟨hk, h⟩
    have readKey : ∀ x, ∃ c : C, ∀ i ∈ s, code i = x → label i = c := by
      intro x
      by_cases existsKey : ∃ j ∈ s, code j = x
      · obtain ⟨j,hj,rfl⟩ := existsKey
        exact ⟨label j, fun i hi e => h i hi j hj e⟩
      · exact ⟨Classical.arbitrary C, fun i hi e => False.elim (existsKey ⟨i,hi,e⟩)⟩
    choose answer ha using readKey
    exact ⟨s.image code, answer, hk, fun i hi =>
      ⟨Finset.mem_image_of_mem code hi, ha (code i) i hi rfl⟩⟩

end Capacity

end Research.Clarification
