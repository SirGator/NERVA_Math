import Research.Model.RevisionMemory

/-!
Two predictions, release at a fixed budget, and a switch between two
readers. Work in exact rational arithmetic. A single update concerns the
current weights, before time averaging. Ranking results need fixed lists
and stated error bounds. No assumptions on the distribution of articles.
-/
namespace Research.SupportMemory

open Finset
variable {I : Type}

section Update
variable [DecidableEq I]

def voltage (w : I → ℚ) (s : Finset I) := ∑ i ∈ s, w i

def step (s : Finset I) (w : I → ℚ) (y : ℚ) (i : I) :=
  w i + if i ∈ s then (y - voltage w s) / (4 * s.card) else 0

theorem overlap_update (s t : Finset I) (w : I → ℚ) (y : ℚ) :
    voltage (step s w y) t = voltage w t +
      (t ∩ s).card * ((y - voltage w s) / (4 * s.card)) := by
  unfold voltage step
  rw [sum_add_distrib, ← sum_filter]
  simp [voltage, filter_mem_eq_inter]

theorem same_cue {s : Finset I} (hs : s.Nonempty) (w : I → ℚ) (y : ℚ) :
    voltage (step s w y) s = (3 * voltage w s + y) / 4 := by
  have hn : (s.card : ℚ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hs
  rw [overlap_update, inter_self]
  field_simp
  ring

theorem error_contraction {s : Finset I} (hs : s.Nonempty) (w : I → ℚ) (y : ℚ) :
    (y - voltage (step s w y) s)^2 = 9/16 * (y - voltage w s)^2 := by
  rw [same_cue hs]
  ring

theorem disjoint_unchanged {s t : Finset I} (hd : Disjoint t s) (w : I → ℚ) (y : ℚ) :
    voltage (step s w y) t = voltage w t := by
  rw [overlap_update, disjoint_iff_inter_eq_empty.mp hd]
  simp

theorem preservation_iff (s t : Finset I) (w : I → ℚ) (y : ℚ) :
    voltage (step s w y) t = voltage w t ↔ Disjoint t s ∨ y = voltage w s := by
  constructor
  · intro h
    by_cases hz : s = ∅
    · simp [hz]
    have hn : (s.card : ℚ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hz)
    rw [overlap_update] at h
    have z := add_eq_left.mp h
    rcases mul_eq_zero.mp z with hc | hr
    · left
      apply disjoint_iff_inter_eq_empty.mpr
      exact card_eq_zero.mp (by exact_mod_cast hc)
    · right
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hr).resolve_right (by positivity))
  · rintro (hd | he)
    · exact disjoint_unchanged hd w y
    · rw [overlap_update, he]
      simp

theorem separate_channels {s : Finset I} (hs : s.Nonempty) (c a : I → ℚ) (h m : ℚ) :
    voltage (step s c h) s - voltage (step s a m) s =
      (3 * (voltage c s - voltage a s) + (h - m)) / 4 := by
  rw [same_cue hs, same_cue hs]
  ring

theorem drift_bound {s t : Finset I} (w : I → ℚ) (y : ℚ) :
    |voltage (step s w y) t - voltage w t| ≤ |y - voltage w s| / 4 := by
  by_cases hz : s = ∅
  · simp [hz,overlap_update]
    positivity
  have hn : (0 : ℚ) < s.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
  have hc : ((t ∩ s).card : ℚ) ≤ s.card := by exact_mod_cast card_le_card inter_subset_right
  rw [overlap_update, add_sub_cancel_left, abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ ((t ∩ s).card : ℚ)),
      abs_of_pos (by positivity : (0 : ℚ) < 4 * (s.card : ℚ))]
  calc
    _ ≤ (s.card : ℚ) * (|y - voltage w s| / (4 * s.card)) := by gcongr
    _ = _ := by field_simp

end Update

/- The signed utility of one answer is the change in exact successes
   relative to withholding it. -/
def net (correct absent : I → ℚ) (i : I) := correct i - absent i

def total (pool chosen : Finset I) (correct absent : I → ℚ) :=
  (∑ i ∈ chosen, correct i) + ∑ i ∈ pool, absent i - ∑ i ∈ chosen, absent i

theorem advantage (pool chosen : Finset I) (c a : I → ℚ) :
    total pool chosen c a = (∑ i ∈ pool, a i) + ∑ i ∈ chosen, net c a i := by
  simp only [total, net, sum_sub_distrib]
  ring

theorem silence_iff (pool chosen : Finset I) (c a : I → ℚ) :
    total pool ∅ c a ≤ total pool chosen c a ↔ (∑ i ∈ chosen, a i) ≤ ∑ i ∈ chosen, c i := by
  simp [total]
  constructor <;> intro h <;> linarith

theorem answerability_fails :
    ∃ c a : Bool → ℚ, (∀ i, 0 ≤ c i ∧ 0 ≤ a i ∧ c i + a i ≤ 1) ∧
      a false < a true ∧ net c a false < net c a true := by
  refine ⟨fun i => if i then 3/4 else 0, fun i => if i then 1/4 else 0, ?_, ?_, ?_⟩
  · intro i
    cases i <;> norm_num
  · norm_num
  · norm_num [net]

section Budget
variable [DecidableEq I]

def Top (pool chosen : Finset I) (s : I → ℚ) :=
  ∀ i ∈ chosen, ∀ j ∈ pool, j ∉ chosen → s j ≤ s i

def Best (pool chosen : Finset I) (s : I → ℚ) :=
  ∀ other ⊆ pool, other.card = chosen.card → (∑ i ∈ other, s i) ≤ ∑ i ∈ chosen, s i

def swapOne (chosen : Finset I) (i j : I) := insert j (chosen.erase i)

theorem swap_size {s : Finset I} {i j : I} (hi : i ∈ s) (hj : j ∉ s) :
    (swapOne s i j).card = s.card := by
  rw [swapOne,card_insert_of_notMem (fun h => hj (mem_of_mem_erase h)),card_erase_of_mem hi]
  have := card_pos.mpr (show s.Nonempty from ⟨_,hi⟩)
  omega

theorem swap_difference {s : Finset I} {i j : I} (hi : i ∈ s) (hj : j ∉ s) (v : I → ℚ) :
    (∑ k ∈ swapOne s i j, v k) - ∑ k ∈ s, v k = v j - v i := by
  rw [swapOne, sum_insert (fun h => hj (mem_of_mem_erase h)), sum_erase_eq_sub hi]
  ring

theorem necessary_order {p s : Finset I} {v : I → ℚ} (hs : s ⊆ p) (h : Best p s v) :
    Top p s v := by
  intro i hi j hj hn
  have hh : swapOne s i j ⊆ p := insert_subset hj (Subset.trans (erase_subset _ _) hs)
  have hb := h _ hh (swap_size hi hn)
  linarith [swap_difference hi hn v]

theorem cancel_common (s t : Finset I) (v : I → ℚ) :
    (∑ k ∈ s, v k) - ∑ k ∈ t, v k = (∑ k ∈ s \ t, v k) - ∑ k ∈ t \ s, v k := by
  have a := sum_sdiff (f := v) (show s ∩ t ⊆ s from inter_subset_left)
  have b := sum_sdiff (f := v) (show s ∩ t ⊆ t from inter_subset_right)
  have e : s \ (s ∩ t) = s \ t := by ext; simp
  have f : t \ (s ∩ t) = t \ s := by ext; simp
  rw [e] at a
  rw [f] at b
  linarith

theorem boundary_bound {p s t : Finset I} {v : I → ℚ} {e : ℚ} (ht : t ⊆ p)
    (hc : t.card = s.card)
    (h : ∀ i ∈ s, ∀ j ∈ p, j ∉ s → v j ≤ v i + e) :
    (∑ i ∈ t, v i) - ∑ i ∈ s, v i ≤ ((t \ s).card : ℚ) * e := by
  rw [cancel_common]
  have he := card_sdiff_comm hc
  by_cases hz : t \ s = ∅
  · have hs : s \ t = ∅ := card_eq_zero.mp (by rw [← he,hz,card_empty])
    simp [hs,hz]
  obtain ⟨j,hj,hmax⟩ := exists_max_image (t \ s) v (nonempty_iff_ne_empty.mpr hz)
  have h₁ := sum_le_sum (s := t \ s) (f := v) (g := fun _ => v j) hmax
  have h₂ : (∑ _i ∈ s \ t, (v j - e)) ≤ ∑ i ∈ s \ t, v i := by
    refine sum_le_sum (fun i hi => ?_)
    exact sub_le_iff_le_add.mpr (h i (mem_sdiff.mp hi).1 j (ht (mem_sdiff.mp hj).1) (mem_sdiff.mp hj).2)
  rw [sum_const,nsmul_eq_mul] at h₁ h₂
  rw [← he] at h₂
  linarith

theorem sufficient_order {p s : Finset I} {v : I → ℚ} (h : Top p s v) : Best p s v := by
  intro t ht hc
  have hh := boundary_bound (v := v) (e := 0) ht hc (by simpa [Top] using h)
  simpa using hh

theorem order_iff {p s : Finset I} (hs : s ⊆ p) (v : I → ℚ) : Best p s v ↔ Top p s v :=
  ⟨necessary_order hs, sufficient_order⟩

theorem correct_budget {p s : Finset I} (hs : s ⊆ p) (c a : I → ℚ) :
    (∀ other ⊆ p, other.card = s.card → total p other c a ≤ total p s c a) ↔ Top p s (net c a) := by
  rw [← order_iff hs]
  simp only [Best,advantage,add_le_add_iff_left]

def Close (p : Finset I) (v w : I → ℚ) (e : ℚ) := ∀ i ∈ p, |v i - w i| ≤ e

theorem regret {p s t : Finset I} {v w : I → ℚ} {e : ℚ} (hs : s ⊆ p) (ht : t ⊆ p)
    (hc : t.card = s.card) (h : Top p s v) (hcw : Close p v w e) :
    (∑ i ∈ t, w i) - ∑ i ∈ s, w i ≤ ((t \ s).card : ℚ) * (2 * e) := by
  refine boundary_bound ht hc ?_
  intro i hi j hj hj'
  linarith [(abs_le.mp (hcw i (hs hi))).2, (abs_le.mp (hcw j hj)).1, h i hi j hj hj']

omit [DecidableEq I] in
theorem two_errors {p : Finset I} {c a f g : I → ℚ} {d e : ℚ}
    (hc : Close p c f d) (ha : Close p a g e) : Close p (net c a) (net f g) (d+e) := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hc i hi)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (ha i hi)
  simp only [net]
  rw [abs_le]
  constructor <;> linarith

def Wide (p s : Finset I) (v : I → ℚ) (e : ℚ) :=
  ∀ i ∈ s, ∀ j ∈ p, j ∉ s → v j + 2 * e ≤ v i

theorem stable_selection {p s : Finset I} {v w : I → ℚ} {e : ℚ} (hs : s ⊆ p)
    (h : Wide p s v e) (hw : Close p v w e) : Best p s w := by
  apply sufficient_order
  intro i hi j hj hj'
  linarith [(abs_le.mp (hw i (hs hi))).2,(abs_le.mp (hw j hj)).1,h i hi j hj hj']

def pullApart (s : Finset I) (v : I → ℚ) (e : ℚ) (i : I) := v i + if i ∈ s then -e else e

theorem extremes_allowed (p s : Finset I) (v : I → ℚ) {e : ℚ} (he : 0 ≤ e) :
    Close p v (pullApart s v e) e := by
  intro i _
  by_cases h : i ∈ s <;> simp [pullApart,h,abs_of_nonneg he]

theorem robust_iff {p s : Finset I} {v : I → ℚ} {e : ℚ} (hs : s ⊆ p) (he : 0 ≤ e) :
    (∀ w, Close p v w e → Best p s w) ↔ Wide p s v e := by
  constructor
  · intro h i hi j hj hn
    have hl := necessary_order hs (h _ (extremes_allowed p s v he)) i hi j hj hn
    simp [pullApart,hi,hn] at hl
    linarith
  · exact fun h _ hw => stable_selection hs h hw

omit [DecidableEq I] in
theorem strict_cut {p : Finset I} (v : I → ℚ) (b : ℚ) :
    Top p (p.filter (fun i => b ≤ v i)) v := by
  intro i hi j hj hn
  have h : ¬b ≤ v j := fun le => hn (mem_filter.mpr ⟨hj,le⟩)
  exact (le_of_not_ge h).trans (mem_filter.mp hi).2

omit [DecidableEq I] in
theorem tie_obstruction {s p : Finset I} {v : I → ℚ} {i j : I}
    (hi : i ∈ s) (hj : j ∈ p) (hn : j ∉ s) (he : v i = v j) :
    ¬ ∃ b, p.filter (fun k => b ≤ v k) = s := by
  rintro ⟨b, hb⟩
  rw [← hb] at hi hn
  exact hn (mem_filter.mpr ⟨hj, he ▸ (mem_filter.mp hi).2⟩)

theorem no_budget_protection :
    ∃ (v w : Bool → ℚ) (s t : Finset Bool), s.card = t.card ∧
      Top univ s v ∧ (∑ i ∈ s, w i) < ∑ i ∈ t, w i := by
  refine ⟨fun i => if i then 1 else 0, fun i => if i then -1 else 1, {true}, {false}, by simp, ?_, by norm_num⟩
  simp [Top]

end Budget

section Route

/-- Gain from switching readers, relative to using the older one. -/
def routed (old fresh : I → ℚ) (take : I → Bool) (i : I) :=
  if take i then fresh i else old i

def oracle (old fresh : I → ℚ) (i : I) : Bool := decide (old i < fresh i)

theorem routing_difference (pool : Finset I) (old fresh : I → ℚ) (take : I → Bool) :
    (∑ i ∈ pool, routed old fresh take i) - ∑ i ∈ pool, old i =
      ∑ i ∈ pool with take i, (fresh i - old i) := by
  rw [← sum_sub_distrib,sum_filter]
  exact sum_congr rfl fun i _ => by cases h : take i <;> simp [routed,h]

theorem optimal_route (old fresh : I → ℚ) (i : I) :
    routed old fresh (oracle old fresh) i = max (old i) (fresh i) := by
  by_cases h : old i < fresh i
  · simp [routed,oracle,h,max_eq_right h.le]
  · simp [routed,oracle,h,max_eq_left (le_of_not_gt h)]

theorem regret_one (old fresh : I → ℚ) (take : I → Bool) (i : I) :
    max (old i) (fresh i) - routed old fresh take i =
      if take i = oracle old fresh i then 0 else |fresh i - old i| := by
  by_cases h : old i < fresh i
  · cases h₁ : take i <;> simp [routed,h₁,oracle,h,max_eq_right h.le,abs_of_pos (sub_pos.mpr h)]
  · have hh := le_of_not_gt h
    cases h₁ : take i <;> simp [routed,h₁,oracle,h,max_eq_left hh,abs_of_nonpos (sub_nonpos.mpr hh)]

theorem route_regret (p : Finset I) (old fresh : I → ℚ) (take : I → Bool) :
    (∑ i ∈ p, max (old i) (fresh i)) - ∑ i ∈ p, routed old fresh take i =
      ∑ i ∈ p with take i ≠ oracle old fresh i, |fresh i - old i| := by
  rw [← sum_sub_distrib, sum_filter]
  exact sum_congr rfl fun i _ => by rw [regret_one]; split <;> simp_all

theorem no_damage_iff (p : Finset I) (old fresh : I → ℚ) (take : I → Bool) :
    (∀ i ∈ p, old i ≤ routed old fresh take i) ↔
      ∀ i ∈ p, fresh i < old i → take i = false := by
  constructor
  · intro h i hi hv
    have ha := h i hi
    cases ht : take i <;> simp [routed, ht] at ha ⊢
    exact (not_le_of_gt hv) ha
  · intro h i hi
    by_cases hv : fresh i < old i
    · simp [routed,h i hi hv]
    · cases ht : take i <;> simp [routed,ht,le_of_not_gt hv]

theorem ambiguous_route {X : Type} {old fresh : I → ℚ} {i j : I} (encode : I → X)
    (he : encode i = encode j) (hi : old i < fresh i) (hj : fresh j < old j)
    (read : X → Bool) :
    routed old fresh (read ∘ encode) i < fresh i ∨ routed old fresh (read ∘ encode) j < old j := by
  cases h : read (encode j) <;> simp [routed,he,h,hi,hj]

theorem best_information {X : Type} (p : Finset I) (encode : I → X)
    (old fresh : I → ℚ) :
    (∃ read : X → Bool, ∀ i ∈ p, routed old fresh (read ∘ encode) i = max (old i) (fresh i)) ↔
      ¬ ∃ i ∈ p, ∃ j ∈ p, encode i = encode j ∧ old i < fresh i ∧ fresh j < old j := by
  constructor
  · rintro ⟨read,h⟩ ⟨i,hi,j,hj,he,h₁,h₂⟩
    rcases ambiguous_route encode he h₁ h₂ read with ha|hb
    · rw [h i hi] at ha
      exact (not_lt_of_ge (le_max_right _ _)) ha
    · rw [h j hj] at hb
      exact (not_lt_of_ge (le_max_left _ _)) hb
  · intro h
    classical
    let read := fun x => decide (∃ i ∈ p, encode i = x ∧ old i < fresh i)
    refine ⟨read,?_⟩
    intro i hi
    by_cases hx : ∃ j ∈ p, encode j = encode i ∧ old j < fresh j
    · obtain ⟨j,hj,he,h₁⟩ := hx
      have hh : old i ≤ fresh i := le_of_not_gt fun h₂ => h ⟨j,hj,i,hi,he,h₁,h₂⟩
      have hr : read (encode i) = true := decide_eq_true ⟨j,hj,he,h₁⟩
      simp [routed,hr,max_eq_right hh]
    · have hh : fresh i ≤ old i := le_of_not_gt fun ht => hx ⟨i,hi,rfl,ht⟩
      have hr : read (encode i) = false := decide_eq_false hx
      simp [routed,hr,max_eq_left hh]

end Route
end Research.SupportMemory
