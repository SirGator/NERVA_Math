module

public import Research.Allometry.Wiring

@[expose] public section

/-! LR-0081. Simple directed contacts, indexed by target. The target's own
index is excluded. No assumption about spatial reach or firing. -/
namespace Research.LinkStudy.Degree
open Finset

abbrev Parents (n : ℕ) := Fin n → Finset (Fin n)
def simple {n} (p : Parents n) : Prop := ∀ v, v ∉ p v
def count {n} (p : Parents n) := ∑ v, (p v).card
def outputs {n} (p : Parents n) (u : Fin n) := univ.filter (fun v => u ∈ p v)
def balanced {n} (p : Parents n) (e : ℕ) : Prop :=
  count p = e ∧ ∀ v, (p v).card = e/n ∨ (p v).card = e/n + 1

variable {n : ℕ} {p : Parents n}

theorem incidence (p : Parents n) : ∑ u, (outputs p u).card = count p := by
  simp only [outputs,card_filter]
  rw [sum_comm]
  simp [count]

theorem local_cap (legal : simple p) (v : Fin n) : (p v).card ≤ n-1 := by
  have sub : p v ⊆ univ.erase v := by
    intro u hu
    exact mem_erase.mpr ⟨fun h => legal v (h ▸ hu),mem_univ _⟩
  simpa using card_le_card sub

theorem global_cap (legal : simple p) : count p ≤ n*(n-1) := by
  simpa [count] using sum_le_sum (s := univ) (fun v _ => local_cap legal v)

theorem regular_count (degree : ℕ) (h : ∀ v, (p v).card = degree) :
    count p = n*degree := by simp [count,h]

theorem realize (d : Fin n → ℕ) (feasible : ∀ v, d v ≤ n-1) :
    ∃ p : Parents n, simple p ∧ ∀ v, (p v).card = d v := by
  have choose : ∀ v, ∃ t ⊆ univ.erase v, t.card = d v := by
    intro v
    exact le_card_iff_exists_subset_card.mp (by simpa using feasible v)
  choose q sub size using choose
  exact ⟨q,fun v h => (mem_erase.mp (sub v h)).1 rfl,size⟩

/-- All budgets up to the exact limit are realizable by at most two
adjacent in-degrees. Additional restrictions can invalidate sufficiency. -/
theorem balanced_iff (e : ℕ) (hn : 0 < n) :
    (∃ p : Parents n, simple p ∧ balanced p e) ↔ e ≤ n*(n-1) := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact h.1 ▸ global_cap hp
  intro enough
  obtain ⟨high,_,size⟩ : ∃ t ⊆ (univ : Finset (Fin n)), t.card = e%n :=
    le_card_iff_exists_subset_card.mp (by simpa using (Nat.mod_lt e hn).le)
  let d := fun v => e/n + if v ∈ high then 1 else 0
  have balance := Nat.div_add_mod e n
  have cap (v : Fin n) : d v ≤ n-1 := by
    unfold d
    split_ifs with h
    · have hpos : 0 < e%n := size ▸ card_pos.mpr ⟨v,h⟩
      have lt : n * (e/n) < n * (n-1) := by omega
      exact Nat.lt_of_mul_lt_mul_left lt
    · rw [add_zero]
      exact Nat.le_of_mul_le_mul_left (by omega : n * (e/n) ≤ n * (n-1)) hn
  obtain ⟨q,leg,hq⟩ := realize d cap
  refine ⟨q,leg,?_,?_⟩
  · simp [count,hq,d,sum_add_distrib,size,balance]
  · intro v
    simp only [hq,d]
    split <;> simp

theorem upper_count {e : ℕ} (h : balanced p e) :
    (univ.filter fun v => (p v).card = e/n+1).card = e%n := by
  have eq (v) : (p v).card = e/n + if (p v).card = e/n+1 then 1 else 0 := by
    rcases h.2 v with H | H <;> simp [H]
  have total : count p = n * (e/n) + (univ.filter fun v => (p v).card = e/n+1).card := by
    unfold count
    conv => lhs; arg 2; ext v; rw [eq v]
    simp [sum_add_distrib]
  have := Nat.div_add_mod e n
  rw [h.1] at total
  omega

/-- A nonzero fixed edge budget reduces the *mean* directed fraction
strictly when the population grows. -/
theorem budget_dilution {a b e : ℚ} (ha : 1 < a) (hb : a < b) (he : 0 < e) :
    e/(b*(b-1)) < e/(a*(a-1)) := by
  apply div_lt_div_of_pos_left he (mul_pos (by linarith) (by linarith))
  nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < b+a-1 by linarith)]

theorem regular_density {n d : ℚ} (hn : 1 < n) :
    n*d/(n*(n-1)) = d/(n-1) :=
  mul_div_mul_left _ _ (by linarith : n ≠ 0)

theorem degree_not_outdegree :
    ∃ p : Parents 4, simple p ∧ (∀ v, (p v).card = 1) ∧
      (outputs p 0).card = 3 ∧ (outputs p 2).card = 0 := by
  refine ⟨fun v => if v = 0 then {1} else {0},?_,?_,?_,?_⟩ <;>
    simp only [simple,outputs] <;> decide

end Research.LinkStudy.Degree
