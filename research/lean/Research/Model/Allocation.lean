module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

public section

/-! Margins, exact exceptions and occupancy of finite streams.
All voltages below are ideal sums. The pair chosen for a correction
is fixed during that correction. No assumption of exact f32 arithmetic. -/
namespace Research.Allocation

section Plasticity

def step (d n : ℚ) : ℚ := max 0 (1 - d) / (2 * n)

theorem own_gap (d n : ℚ) (hn : 0 < n) :
    d + 2 * n * step d n = max 1 d := by
  have hn' : 2 * n ≠ 0 := by linarith
  unfold step
  rw [mul_div_cancel₀ _ hn']
  rcases le_total d 1 with h | h
  · rw [max_eq_right (by linarith : 0 ≤ 1 - d), max_eq_left h]
    ring
  · rw [max_eq_left (by linarith : 1 - d ≤ 0), max_eq_right h, add_zero]

theorem third_winner :
    let a : ℚ := 0
    let b : ℚ := 4
    let c : ℚ := 3
    let δ := step (a - b) 1
    b > c ∧ c > a ∧ (a + δ) - (b - δ) = 1 ∧ c > a + δ := by
  norm_num [step]

theorem interference (a b k δ : ℚ) :
    (a + k * δ) - (b - k * δ) = a - b + 2 * k * δ := by
  ring

theorem protected_winner (a b k δ : ℚ) (h : 2 * k * δ < b - a) :
    a + k * δ < b - k * δ := by
  linarith

theorem matched_gain {I : Type} (s : Finset I) (gain : I → ℚ) (δ : ℚ)
    (hs : (s.card : ℚ) ≠ 0) :
    (∑ i ∈ s, δ * gain i) = (s.card : ℚ) * (δ * ((∑ i ∈ s, gain i) / s.card)) := by
  rw [← Finset.mul_sum]
  field_simp

theorem redistribution :
    let x : ℚ := 1
    let y : ℚ := 1 / 2
    let m := (x + y) / 2
    x + y = m + m ∧ x > m ∧ y < m := by
  norm_num

end Plasticity

section Addresses

variable {I C : Type}

theorem full_match [DecidableEq I] (a b : Finset I) :
    2 * (a ∩ b).card = a.card + b.card ↔ a = b := by
  constructor
  · intro h
    have ha := Finset.inter_subset_left (s₁ := a) (s₂ := b)
    have hb := Finset.inter_subset_right (s₁ := a) (s₂ := b)
    have h₁ := Finset.card_le_card ha
    have h₂ := Finset.card_le_card hb
    exact (Finset.eq_of_subset_of_card_le ha (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le hb (by omega))
  · rintro rfl
    simp [two_mul]

def answer (base : I → C) (memory : I → Option C) (i : I) : C :=
  (memory i).getD (base i)

theorem absent (base : I → C) (mem : I → Option C) (i : I) (h : mem i = none) :
    answer base mem i = base i := by
  simp [answer, h]

theorem collision (encode : I → C) (a b : I) (h : encode a = encode b)
    {D : Type} (classifier : C → D) (target : I → D) (hne : target a ≠ target b) :
    classifier (encode a) ≠ target a ∨ classifier (encode b) ≠ target b := by
  by_cases ha : classifier (encode a) = target a
  · exact Or.inr fun hb => hne (ha.symm.trans ((congrArg classifier h).trans hb))
  · exact Or.inl ha

variable [DecidableEq I] [DecidableEq C]

def put (base : I → C) (mem : I → Option C) (i : I) (t : C) (j : I) : Option C :=
  if j = i then if base i = t then none else some t else mem j

theorem teach (base : I → C) (mem : I → Option C) (i : I) (t : C) :
    answer base (put base mem i t) i = t := by
  by_cases h : base i = t <;> simp [answer, put, h]

theorem preserve (base : I → C) (mem : I → Option C) (i j : I) (t : C) (h : j ≠ i) :
    answer base (put base mem i t) j = answer base mem j := by
  simp [answer, put, h]

theorem admission (base : I → C) (mem : I → Option C) (i : I) (t : C) :
    put base mem i t i = none ↔ base i = t := by
  by_cases h : base i = t <;> simp [put, h]

def needed (s : Finset I) (base target : I → C) : Finset I :=
  s.filter (fun i => base i ≠ target i)

def live (s : Finset I) (mem : I → Option C) : Finset I :=
  s.filter (fun i => mem i ≠ none)

theorem faults (s : Finset I) (base target : I → C) (mem : I → Option C) :
    (needed s base target).card ≤ (live s mem).card +
      (needed s (answer base mem) target).card := by
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro i hi
  obtain ⟨his, h⟩ := Finset.mem_filter.mp hi
  by_cases hm : mem i = none
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨his, by rwa [absent base mem i hm]⟩))
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨his, hm⟩))

theorem capacity (s : Finset I) (base target : I → C) (budget : ℕ) :
    (∃ mem : I → Option C, (live s mem).card ≤ budget ∧
      ∀ i ∈ s, answer base mem i = target i) ↔ (needed s base target).card ≤ budget := by
  constructor
  · rintro ⟨mem, bound, hit⟩
    have hempty : needed s (answer base mem) target = ∅ := by
      exact Finset.filter_eq_empty_iff.mpr (fun i hi => not_not.mpr (hit i hi))
    have h := faults s base target mem
    rw [hempty, Finset.card_empty, add_zero] at h
    exact h.trans bound
  · intro h
    let mem := fun i => if base i = target i then none else some (target i)
    refine ⟨mem, ?_, ?_⟩
    · have heq : live s mem = needed s base target := by
        ext i
        by_cases eq : base i = target i <;> simp [live, needed, mem, eq]
      rwa [heq]
    · intro i _
      by_cases eq : base i = target i <;> simp [answer, mem, eq]

end Addresses

section Streams
variable {I : Type} [DecidableEq I]

/-- True denotes an exception. False denotes a return to the slow rule. -/
def update (s : Finset I) (e : I × Bool) : Finset I :=
  if e.2 then insert e.1 s else s.erase e.1

def peak (s : Finset I) : List (I × Bool) → ℕ
  | [] => s.card
  | e :: es => max s.card (peak (update s e) es)

theorem peak_iff (s : Finset I) (es : List (I × Bool)) (b : ℕ) :
    peak s es ≤ b ↔ ∀ u v, es = u ++ v → (u.foldl update s).card ≤ b := by
  induction es generalizing s with
  | nil =>
    constructor
    · intro h u v eq
      cases u with
      | nil => exact h
      | cons => cases eq
    · intro h
      exact h [] [] rfl
  | cons e es ih =>
    rw [peak, max_le_iff, ih]
    constructor
    · rintro ⟨head, tail⟩ u v eq
      cases u with
      | nil => exact head
      | cons a u =>
        cases eq
        exact tail u v rfl
    · intro h
      exact ⟨h [] (e :: es) rfl, fun u v eq => h (e :: u) v (by simp [eq])⟩

theorem release_first (s : Finset I) (a b : I) (ha : a ∈ s) (hb : b ∉ s) :
    peak s [(a,false),(b,true)] = s.card ∧
    peak s [(b,true),(a,false)] = s.card + 1 := by
  have hb' : b ∉ s.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  have ha' : a ∈ insert b s := Finset.mem_insert_of_mem ha
  have pos := Finset.card_pos.mpr ⟨a, ha⟩
  simp only [peak, update, Bool.false_eq_true, ite_false, ite_true,
    Finset.card_insert_of_notMem hb', Finset.card_erase_of_mem ha,
    Finset.card_erase_of_mem ha', Finset.card_insert_of_notMem hb]
  omega

theorem same_final (s : Finset I) (a b : I) (ha : a ∈ s) (hb : b ∉ s) :
    [(a,false),(b,true)].foldl update s = [(b,true),(a,false)].foldl update s := by
  have h : b ≠ a := fun eq => hb (eq.symm ▸ ha)
  ext i
  simp [update]
  grind

theorem lost_until_relearned (s : Finset I) (j : I) (h : j ∉ s) (es : List (I × Bool))
    (fresh : ∀ e ∈ es, e.1 ≠ j) : j ∉ es.foldl update s := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
    apply ih
    · have ne := (fresh e List.mem_cons_self).symm
      cases e with
      | mk i f =>
        cases f <;> simp_all [update]
    · exact fun a ha => fresh a (List.mem_cons_of_mem _ ha)

/-- Every observed prefix has a representable target, on one fixed domain.
The witness memory may be chosen separately after each prefix. -/
theorem stream_budget (domain s : Finset I) (es : List (I × Bool)) (b : ℕ)
    (inside : ∀ u v, es = u ++ v → u.foldl update s ⊆ domain) :
    peak s es ≤ b ↔ ∀ u v, es = u ++ v →
      ∃ mem : I → Option Bool, (live domain mem).card ≤ b ∧
      ∀ i ∈ domain, answer (fun _ => false) mem i = decide (i ∈ u.foldl update s) := by
  rw [peak_iff]
  have eq (u v : List (I × Bool)) (h : es = u ++ v) :
      needed domain (fun _ => false) (fun i => decide (i ∈ u.foldl update s)) =
        u.foldl update s := by
    ext i
    by_cases hi : i ∈ u.foldl update s
    · simp [needed, hi, inside u v h hi]
    · simp [needed, hi]
  constructor
  · intro bound u v h
    apply (capacity domain (fun _ => false)
      (fun i => decide (i ∈ u.foldl update s)) b).mpr
    rw [eq u v h]
    exact bound u v h
  · intro good u v h
    have bound := (capacity domain (fun _ => false)
      (fun i => decide (i ∈ u.foldl update s)) b).mp (good u v h)
    rwa [eq u v h] at bound

/-- If two old keys are still valid, no fixed single-key choice can
protect both possible next requests, even if one key was seen more often. -/
theorem eviction_dilemma (a b : I) (hne : a ≠ b) (kept : Finset I) (h : kept.card ≤ 1) :
    a ∉ kept ∨ b ∉ kept := by
  by_cases ha : a ∈ kept
  · refine Or.inr fun hb => ?_
    exact hne (Finset.card_le_one.mp h a ha b hb)
  · exact Or.inl ha

end Streams

end Research.Allocation
