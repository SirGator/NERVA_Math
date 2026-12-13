module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-! Binding a remembered start to an endpoint. Statements about four candidate
positions require that all four combinations be valid in one window. -/
namespace Research.BindingReader

section Interaction
variable {A B : Type}

/-- Isolates the part that cannot be changed by individual boundary scores. -/
def mixed (f : A → B → ℚ) (a b : A) (c d : B) : ℚ :=
  f a c + f b d - f a d - f b c

theorem independent (u : A → ℚ) (v : B → ℚ) (a b : A) (c d : B) :
    mixed (fun i j => u i + v j) a b c d = 0 := by
  unfold mixed
  ring

theorem additive_iff (f : A → B → ℚ) (a : A) (c : B) :
    (∃ u : A → ℚ, ∃ v : B → ℚ, ∀ i j, f i j = u i + v j) ↔
      ∀ i j, mixed f i a j c = 0 := by
  constructor
  · rintro ⟨u,v,h⟩ i j
    simp only [mixed,h]
    ring
  · intro h
    refine ⟨fun i => f i c, fun j => f a j - f a c, ?_⟩
    intro i j
    have := h i j
    unfold mixed at this
    dsimp
    linarith

theorem uniform_error (f : A → B → ℚ) (u : A → ℚ) (v : B → ℚ)
    (a b : A) (c d : B) (ε : ℚ) (h : ∀ i j, |f i j - (u i + v j)| ≤ ε) :
    |mixed f a b c d| ≤ 4 * ε := by
  have h₁ := abs_le.mp (h a c)
  have h₂ := abs_le.mp (h b d)
  have h₃ := abs_le.mp (h a d)
  have h₄ := abs_le.mp (h b c)
  unfold mixed
  rw [abs_le]
  constructor <;> linarith

theorem no_switch (u : A → ℚ) (v : B → ℚ) (a b : A) (c d : B)
    (better : u b + v c < u a + v c) : u b + v d < u a + v d := by
  linarith

/-- Two consecutive starts followed by two consecutive ends.
The first start receives +1, the second −1. The endpoint weights are
opposite, with gain g including the common normalization. -/
def switches (a b c d g r : ℚ) : Prop :=
  b + c - g*r < a + c + g*r^2 ∧ a + d - g*r^3 < b + d + g*r^2

theorem switch_iff (a b c d g r : ℚ) : switches a b c d g r ↔
    -(g*(r^2+r)) < a-b ∧ a-b < g*(r^3+r^2) := by
  unfold switches
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem erased (a b c d g : ℚ) : ¬ switches a b c d g 0 := by
  rw [switch_iff]
  rintro ⟨h,k⟩
  norm_num at h k
  linarith

theorem positive_memory (a c d g r : ℚ) (gpos : 0 < g) (rpos : 0 < r) :
    switches a a c d g r := by
  rw [switch_iff, sub_self]
  have two := mul_pos rpos rpos
  have three := mul_pos two rpos
  constructor
  · have := mul_pos gpos (add_pos two rpos)
    linarith
  · have := mul_pos gpos (add_pos three two)
    linarith

theorem concrete_switch (c d : ℚ) : switches 1 (49/50) c d (1/4) (3/4) := by
  rw [switch_iff]
  norm_num

end Interaction

section IntegerCell

abbrev Signal := Fin 16 → ℤ

def unit : ℤ := 1048576
def scale : ℤ := 4*unit*unit
def mass (x : Signal) : ℤ := ∑ i, |x i|
def link (x y : Signal) : ℤ := ∑ i, x i * y i
def ceiling (x y : Signal) : ℤ := min (mass x * unit) (mass y * unit)

theorem one_side (x y : Signal) (h : ∀ i, |y i| ≤ unit) :
    |link x y| ≤ mass x * unit := by
  unfold mass link
  rw [Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem bounded (x z y : Signal)
    (hx : ∀ i, |x i| ≤ unit) (hy : ∀ i, |y i| ≤ unit)
    (leak : ∀ i, |z i| ≤ |x i|) : |link z y| ≤ ceiling x y := by
  have hz : ∀ i, |z i| ≤ unit := fun i => le_trans (leak i) (hx i)
  apply le_min
  · refine le_trans (one_side z y hy) ?_
    have h : mass z ≤ mass x := Finset.sum_le_sum (fun i _ => leak i)
    exact mul_le_mul_of_nonneg_right h (by decide)
  · have swap : link z y = link y z := by simp [link,mul_comm]
    rw [swap]
    exact one_side y z hz

theorem skip (a b second : ℤ) (x z y : Signal)
    (hx : ∀ i, |x i| ≤ unit) (hy : ∀ i, |y i| ≤ unit)
    (leak : ∀ i, |z i| ≤ |x i|) (tooLow : a+b+ceiling x y < second) :
    a + b + link z y < second := by
  have h := le_trans (le_abs_self _) (bounded x z y hx hy leak)
  omega

theorem magnitude (x : Signal) (h : ∀ i, |x i| ≤ unit) :
    mass x ≤ 16*unit := by
  calc
    mass x ≤ ∑ _ : Fin 16, unit := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

theorem capacity (x z y : Signal)
    (hx : ∀ i, |x i| ≤ unit) (hy : ∀ i, |y i| ≤ unit)
    (leak : ∀ i, |z i| ≤ |x i|) :
    |link z y| ≤ 4*scale := by
  have h := le_trans (bounded x z y hx hy leak) (min_le_left _ _)
  have hm := magnitude x hx
  unfold unit at hm h
  unfold scale unit
  omega

theorem safe_score (a b correction : ℤ) (ha : |a| ≤ 1024*scale)
    (hb : |b| ≤ 1024*scale) (hc : |correction| ≤ 4*scale) :
    |a+b+correction| ≤ 2052*scale := by
  have := abs_le.mp ha
  have := abs_le.mp hb
  have := abs_le.mp hc
  rw [abs_le]
  constructor <;> linarith

theorem safe_gap (u v : ℤ) (hu : |u| ≤ 2052*scale) (hv : |v| ≤ 2052*scale) :
    |u-v| ≤ 9223372036854775807 := by
  unfold scale unit at hu hv
  rw [abs_le] at hu hv ⊢
  omega

theorem across_windows (best null₁ runner null₂ : ℤ)
    (h₁ : |best| ≤ 2052*scale) (h₂ : |null₁| ≤ 2052*scale)
    (h₃ : |runner| ≤ 2052*scale) (h₄ : |null₂| ≤ 2052*scale)
    (margin : 16*scale < best-null₁-(runner-null₂))
    (x y z w : ℤ) (hx : |x| ≤ 4*scale) (hy : |y| ≤ 4*scale)
    (hz : |z| ≤ 4*scale) (hw : |w| ≤ 4*scale) :
    runner+z-(null₂+w) < best+x-(null₁+y) ∧
      |best-null₁-(runner-null₂)| ≤ 9223372036854775807 := by
  unfold scale unit at *
  rw [abs_le] at h₁ h₂ h₃ h₄ hx hy hz hw
  rw [abs_le]
  omega

end IntegerCell

section Competition

variable {ι : Type}

/-- Strict inhibition by every competitor, in integer score units. -/
def passes (s : ι → ℤ) (k : ℤ) (i : ι) : Prop :=
  ∀ j, j ≠ i → k < s i - s j

theorem passes_iff (s : ι → ℤ) (k : ℤ) {i j : ι} (h : j ≠ i)
    (runner : ∀ l, l ≠ i → s l ≤ s j) :
    passes s k i ↔ k < s i - s j := by
  constructor
  · exact fun accept => accept j h
  · intro lead l hl
    have := runner l hl
    omega

theorem exclusive (s : ι → ℤ) {k : ℤ} (hk : 0 ≤ k) {i j : ι}
    (hi : passes s k i) (hj : passes s k j) : i = j := by
  by_contra ne
  have a := hi j (Ne.symm ne)
  have b := hj i ne
  omega

theorem common_shift (s : ι → ℤ) (k offset : ℤ) (i : ι) :
    passes (fun j => s j + offset) k i ↔ passes s k i := by
  simp only [passes, add_sub_add_right_eq_sub]

theorem resistant (s t : ι → ℤ) (k ε : ℤ) (i : ι)
    (error : ∀ j, |t j - s j| ≤ ε) (h : passes s (k + 2*ε) i) :
    passes t k i := by
  intro j hj
  have hi := abs_le.mp (error i)
  have hj' := abs_le.mp (error j)
  have := h j hj
  omega

/-- Two largest values after including p with remaining scores a ≥ b ≥ ... -/
def insertedGap (p a b : ℤ) : ℤ := max p a - max b (min p a)

/-- Exact circumstances in which deleting one source creates an answer. -/
theorem release_iff (p a b k : ℤ) (ordered : b ≤ a) :
    (insertedGap p a b ≤ k ∧ k < a - b) ↔
      k < a - b ∧ a - k ≤ p ∧ p ≤ a + k := by
  unfold insertedGap
  omega

theorem absolute_deletion (p a k : ℤ) (stop : max p a ≤ k) : a ≤ k := by
  exact le_trans (le_max_right _ _) stop

/-- A rule that refuses ties cannot also preserve every refusal under
    source deletion, unless it always refuses on the smaller panel. -/
theorem tie_obstruction (small : ℤ → ℤ → ℤ → Prop) (large : ℤ → ℤ → ℤ → ℤ → Prop)
    (ties : ∀ a b c, c ≤ b → b ≤ a → ¬ large a a b c)
    (stable : ∀ p a b c, c ≤ b → b ≤ a → ¬ large p a b c → ¬ small a b c)
    (a b c : ℤ) (h : c ≤ b) (g : b ≤ a) : ¬ small a b c :=
  stable a a b c h g (ties a b c h g)

end Competition

section Inhibition

/-- Rational membrane calculation at the second presentation. r is the
    remaining magnitude of an inhibitory input after the prior refusal. -/
def fires (r : ℚ) (prior request : Bool) : Prop :=
  1 ≤ (if request then (3:ℚ)/2 else 0) - (if prior then 0 else r)

theorem inhibition_cutoff {r : ℚ} (hr : 0 ≤ r) (prior request : Bool) :
    fires r prior request ↔
      request = true ∧ (prior = true ∨ r ≤ (1:ℚ)/2) := by
  cases prior <;> cases request <;> norm_num [fires]
  · linarith
  · constructor <;> intro <;> linarith

/-- The expected response to the same current request requires two
    distinguishable states when the inhibitory trace is strong enough. -/
theorem history_separation {S : Type} (store : Bool → S) (emit : S → Bool → Prop)
    (r : ℚ) (hr : (1:ℚ)/2 < r)
    (correct : ∀ b q, emit (store b) q ↔ fires r b q) :
    store false ≠ store true := by
  intro collapse
  have yes : fires r true true := by norm_num [fires]
  have no : ¬ fires r false true := by
    norm_num [fires]
    linarith
  have signal := (correct true true).mpr yes
  rw [← collapse] at signal
  exact no ((correct false true).mp signal)

/-- The current request is present. Additive error may differ on the two trials. -/
def separates (r ε gain : ℚ) : Prop :=
  ∀ e : ℚ, |e| ≤ ε → 1 ≤ gain + e ∧ gain + e - r < 1

theorem gain_interval (r ε gain : ℚ) (hε : 0 ≤ ε) :
    separates r ε gain ↔ 1 + ε ≤ gain ∧ gain < 1 + r - ε := by
  constructor
  · intro test
    have low := (test (-ε) (by rw [abs_neg, abs_of_nonneg hε])).1
    have high := (test ε (by rw [abs_of_nonneg hε])).2
    constructor <;> linarith
  · rintro ⟨hl,hu⟩ e he
    rw [abs_le] at he
    constructor <;> linarith

theorem robust_history_iff (r ε : ℚ) (hε : 0 ≤ ε) :
    (∃ gain, separates r ε gain) ↔ 2*ε < r := by
  constructor
  · rintro ⟨gain,h⟩
    have := (gain_interval r ε gain hε).mp h
    linarith
  · intro h
    exact ⟨1 + ε, (gain_interval r ε _ hε).mpr ⟨le_rfl, by linarith⟩⟩

end Inhibition

end Research.BindingReader
