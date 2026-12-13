import Research.Model.ResponseMemory

/-!
Binding two questions to two spans, and robustness of a finite assignment.
The score table may include any cue, training rule and memory. Bounds are for
independently perturbed table entries, not for individual synapses.
-/
namespace Research.EventMemory

variable {Q A : Type}

/-- Advantage of the intended binding over the exchanged binding. -/
def cross (s : Q → A → ℚ) (q r : Q) (a b : A) :=
  s q a + s r b - (s q b + s r a)

def AdditiveTable (s : Q → A → ℚ) : Prop :=
  ∃ (u : Q → ℚ) (v : A → ℚ), ∀ q a, s q a = u q + v a

theorem cross_diff (s : Q → A → ℚ) (q r : Q) (a b : A) :
    cross s q r a b = (s q a - s q b) - (s r a - s r b) := by
  unfold cross
  ring

theorem cross_flip (s : Q → A → ℚ) (q r : Q) (a b : A) :
    cross s r q a b = -cross s q r a b := by
  unfold cross
  ring

theorem cross_offset (s : Q → A → ℚ) (q r : Q) (a b : A) (u : Q → ℚ) (v : A → ℚ) :
    cross (fun i j => s i j + u i + v j) q r a b = cross s q r a b := by
  unfold cross
  ring

theorem additive_zero {s : Q → A → ℚ} (hs : AdditiveTable s) (q r : Q) (a b : A) :
    cross s q r a b = 0 := by
  obtain ⟨u,v,h⟩ := hs
  simp only [cross,h]
  ring

theorem additive_iff (s : Q → A → ℚ) (q₀ : Q) (a₀ : A) :
    AdditiveTable s ↔ ∀ q a, cross s q q₀ a a₀ = 0 := by
  constructor
  · exact fun h q a => additive_zero h q q₀ a a₀
  · intro h
    refine ⟨fun q => s q a₀, fun a => s q₀ a - s q₀ a₀, ?_⟩
    intro q a
    have eq := h q a
    unfold cross at eq
    linarith

theorem same_gate {G : Type} (route : Q → G) (f : G → A → ℚ)
    (u : Q → ℚ) {q r : Q} (he : route q = route r) (a b : A) :
    cross (fun i j => f (route i) j + u i) q r a b = 0 := by
  simp only [cross,he]
  ring

theorem gate_necessary {G : Type} (route : Q → G) (f : G → A → ℚ)
    {q r : Q} {a b : A} (h : 0 < cross (fun i => f (route i)) q r a b) :
    route q ≠ route r := by
  intro he
  rw [cross_diff, he] at h
  linarith

theorem fixed_readout {G : Type} (route : Q → G) (answer : G → A)
    {q r : Q} (he : route q = route r) {a b : A} (hne : a ≠ b) :
    ¬ (answer (route q) = a ∧ answer (route r) = b) := by
  rintro ⟨ha,hb⟩
  exact hne (ha.symm.trans ((congrArg answer he).trans hb))

theorem both_strict {s : Q → A → ℚ} {q r : Q} {a b : A}
    (h₁ : s q b < s q a) (h₂ : s r a < s r b) : 0 < cross s q r a b := by
  unfold cross
  linarith

theorem contrast_weaker :
    ∃ s : Bool → Bool → ℚ, 0 < cross s false true false true ∧
      s false true < s false false ∧ s true true < s true false := by
  refine ⟨fun i j => if j then 0 else if i then 1 else 2, ?_⟩
  norm_num [cross]

def Near (e : ℚ) (s t : Q → A → ℚ) : Prop := ∀ i j, |t i j - s i j| ≤ e

variable {e : ℚ} {s t : Q → A → ℚ}

theorem cross_lipschitz (h : Near e s t) (q r : Q) (a b : A) :
    |cross t q r a b - cross s q r a b| ≤ 4 * e := by
  have h₁ := abs_le.mp (h q a)
  have h₂ := abs_le.mp (h r b)
  have h₃ := abs_le.mp (h q b)
  have h₄ := abs_le.mp (h r a)
  unfold cross
  rw [abs_le]
  constructor <;> linarith

theorem robust_pair (h : Near e s t) {q r : Q} {a b : A}
    (gap : 4 * e < cross s q r a b) : 0 < cross t q r a b := by
  have ht := abs_le.mp (cross_lipschitz h q r a b)
  linarith

theorem distance_lower (h : Near e s t) (ht : AdditiveTable t)
    (q r : Q) (a b : A) : |cross s q r a b| / 4 ≤ e := by
  have he := cross_lipschitz h q r a b
  rw [additive_zero ht, zero_sub, abs_neg] at he
  linarith

variable {I : Type} [DecidableEq I]

def harder (s : I → I → ℚ) (e : ℚ) (i j : I) := s i j + if i = j then -e else e

theorem harder_near (s : I → I → ℚ) (he : 0 ≤ e) : Near e s (harder s e) := by
  intro i j
  unfold harder
  split <;> simp [abs_of_nonneg he]

theorem harder_cross (s : I → I → ℚ) (e : ℚ) {i j : I} (hne : i ≠ j) :
    cross (harder s e) i j i j = cross s i j i j - 4*e := by
  simp [cross,harder,hne,Ne.symm hne]
  ring

theorem robust_pair_iff (s : I → I → ℚ) (he : 0 ≤ e) {i j : I} (hne : i ≠ j) :
    (∀ t, Near e s t → 0 < cross t i j i j) ↔ 4*e < cross s i j i j := by
  constructor
  · intro h
    have hh := h _ (harder_near s he)
    rw [harder_cross s e hne] at hh
    linarith
  · intro gap t ht
    exact robust_pair ht gap

abbrev Block := Bool → Bool → ℚ

def flatten (s : Block) := harder s (cross s false true false true / 4)

theorem flat_additive (s : Block) : AdditiveTable (flatten s) := by
  rw [additive_iff _ true true]
  intro q a
  cases q <;> cases a <;> simp [cross,flatten,harder] <;> ring

theorem flat_bound (s : Block) : Near (|cross s false true false true|/4) s (flatten s) := by
  intro i j
  unfold flatten harder
  split <;> simp [abs_div]

theorem best_approximation (s : Block) (e : ℚ) :
    (∃ t, Near e s t ∧ AdditiveTable t) ↔ |cross s false true false true|/4 ≤ e := by
  constructor
  · rintro ⟨t,h,ha⟩
    exact distance_lower h ha _ _ _ _
  · intro h
    exact ⟨flatten s, fun i j => (flat_bound s i j).trans h, flat_additive s⟩

theorem score_interaction (u v : Block) :
    cross (fun i j => u i j + v i j) false true false true =
    cross u false true false true + cross v false true false true := by
  unfold cross
  ring

theorem product_interaction (u v : Bool → ℚ) :
    cross (fun i j => u i * v j) false true false true =
    (u false - u true) * (v false - v true) := by
  unfold cross
  ring

theorem product_sensitive (u v : Bool → ℚ) :
    cross (fun i j => u i * v j) false true false true ≠ 0 ↔
      u false ≠ u true ∧ v false ≠ v true := by
  rw [product_interaction, mul_ne_zero_iff, sub_ne_zero, sub_ne_zero]

variable [Fintype I]

def margin (s : I → I → ℚ) (π : Equiv.Perm I) := ∑ i, (s i i - s i (π i))
def penalty (π : Equiv.Perm I) (e : ℚ) := ∑ i, if i = π i then 0 else 2 * e

omit [DecidableEq I] in
theorem margin_zero (s : I → I → ℚ) : margin s (Equiv.refl I) = 0 := by
  simp [margin]

omit [DecidableEq I] in
theorem additive_tie {s : I → I → ℚ} (hs : AdditiveTable s) (π : Equiv.Perm I) :
    margin s π = 0 := by
  obtain ⟨u,v,h⟩ := hs
  simp only [margin,h,Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp π v,sub_self]

theorem worst_margin (s : I → I → ℚ) (π : Equiv.Perm I) (e : ℚ) :
    margin (harder s e) π = margin s π - penalty π e := by
  unfold margin penalty
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = π i
  · simp [← h]
  · simp [harder,h]
    ring

theorem margin_bound {s t : I → I → ℚ} (h : Near e s t) (π : Equiv.Perm I) :
    margin s π - penalty π e ≤ margin t π := by
  unfold margin penalty
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases he : i = π i
  · simp [← he]
  · rw [ite_eq_right he]
    linarith [(abs_le.mp (h i i)).1,(abs_le.mp (h i (π i))).2]

theorem robust_matching (s : I → I → ℚ) (he : 0 ≤ e) :
    (∀ t, Near e s t → ∀ π, π ≠ Equiv.refl I → 0 < margin t π) ↔
    (∀ π, π ≠ Equiv.refl I → penalty π e < margin s π) := by
  constructor
  · intro h π hp
    have hh := h _ (harder_near s he) π hp
    rw [worst_margin] at hh
    exact sub_pos.mp hh
  · intro h t ht π hp
    exact lt_of_lt_of_le (sub_pos.mpr (h π hp)) (margin_bound ht π)

omit [DecidableEq I] in
theorem strict_rows {s : I → I → ℚ} (h : ∀ i j, i ≠ j → s i j < s i i)
    (π : Equiv.Perm I) (hp : π ≠ Equiv.refl I) : 0 < margin s π := by
  have hm : ∃ i, i ≠ π i := by
    by_contra! hsame
    apply hp
    ext i
    exact (hsame i).symm
  obtain ⟨i,hi⟩ := hm
  apply Finset.sum_pos'
  · intro j _
    by_cases hj : j = π j
    · simp [← hj]
    · exact (sub_pos.mpr (h j _ hj)).le
  · exact ⟨i,Finset.mem_univ _,sub_pos.mpr (h i _ hi)⟩

def cyclic (i j : Fin 3) : ℚ :=
  if i = j then 0 else if j = i + 1 then 1 else -2

def rotate : Equiv.Perm (Fin 3) where
  toFun i := i+1
  invFun i := i+2
  left_inv := by decide
  right_inv := by decide

theorem pairs_positive : ∀ i j : Fin 3, i ≠ j → 0 < cross cyclic i j i j := by decide +kernel

theorem cycle_better : margin cyclic rotate = -3 := by
  rw [margin,Fin.sum_univ_three]
  decide +kernel

end Research.EventMemory
