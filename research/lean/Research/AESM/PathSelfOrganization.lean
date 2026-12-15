module

public import Research.AESM.StructuralPlasticity
public import Research.Scaling.Locality
public import Research.Temporal.Integration

@[expose] public section

/-! LR-0077. Local opportunities, time-respecting routes and threshold
responses are separate predicates. Growth receives no outcome score. -/
namespace Research.AESM.PathSelfOrganization

open DynamicGeometry Scaling.Locality Temporal.Integration

/-- A reduced one-candidate gate. A competing winner, if present, must
already be accounted for by the residual resources and free slot. -/
def ready (level count degree cap funds cost : ℕ) : Prop :=
  level ≤ count ∧ degree < cap ∧ cost ≤ funds

theorem delayed_admission {count level degree cap funds cost : ℕ}
    (room : degree < cap) (money : cost ≤ funds) (n : ℕ) :
    ready level (count+n) degree cap funds cost ↔ level-count ≤ n := by
  unfold ready
  omega

def edge (g : ℕ → Graph) (u v t d : ℕ) :=
  ∃ e ∈ (g t).links, (g t).src e = u ∧ (g t).dst e = v ∧ (g t).delay e = d

theorem two_stage (g : ℕ → Graph) (ok : ∀ t, Valid (g t)) {u v w e f : ℕ}
    (first : e ∈ (g 0).links) (src : (g 0).src e = u) (via : (g 0).dst e = v)
    (second : f ∈ (g ((g 0).delay e)).links)
    (fromVia : (g ((g 0).delay e)).src f = v)
    (toEnd : (g ((g 0).delay e)).dst f = w) :
    Arrival (edge g) (· = u) w ((g 0).delay e + (g ((g 0).delay e)).delay f) := by
  have mid : Arrival (edge g) (· = u) v (0+(g 0).delay e) :=
    .send (.start (v:=u) rfl) ⟨e,first,src,via,rfl⟩ (ok 0 e first).2.2
  rw [zero_add] at mid
  exact .send mid ⟨f,second,fromVia,toEnd,rfl⟩ (ok _ f second).2.2

theorem closed_cut (g : ℕ → Graph) (inside : ℕ → Prop) {u v : ℕ} (start : inside u)
    (noExit : ∀ t, ∀ e ∈ (g t).links, inside ((g t).src e) → inside ((g t).dst e))
    (outside : ¬ inside v) (t : ℕ) : ¬ Arrival (edge g) (· = u) v t := by
  apply no_path (edge g) (· = u) inside _ _ outside
  · rintro w rfl
    exact start
  · rintro a b time d ⟨e,live,rfl,rfl,_⟩ ha
    exact noExit time e live ha

/-- With freely selectable integral delays, two emissions can align
exactly iff the permitted delay interval spans their separation. -/
theorem synchronizable {x y lo hi : ℕ} (order : x ≤ y) (box : lo ≤ hi) :
    (∃ a b : ℕ, a ∈ Set.Icc lo hi ∧ b ∈ Set.Icc lo hi ∧ x+a = y+b) ↔
      y-x ≤ hi-lo := by
  simp only [Set.mem_Icc]
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    omega
  · intro h
    exact ⟨lo+(y-x),lo,by omega⟩

theorem grid_obstruction {x y a b step : ℕ} (off : x%step ≠ y%step) :
    x + a*step ≠ y + b*step := by
  intro eq
  apply off
  simpa using congrArg (· % step) eq

theorem threshold_switch {a b gap τ : ℝ} (t : 0 < τ) (large : τ ≤ gap)
    (sum : 1 ≤ a+b) (left : a ≤ 0.6) (right : b ≤ 0.6) :
    potential a b gap τ < 1 ∧ 1 ≤ potential a b 0 τ := by
  obtain ⟨hit,miss⟩ := internal_selectivity t sum left right
  refine ⟨?_,hit⟩
  rcases large.eq_or_lt with rfl|lt
  · exact miss
  · exact (shorter_gap (by linarith) t lt).trans miss

/-- Exact real bound. The ratio 6/4 gives at most a quarter of the
previous potential. Twelve applications of exp(x) ≥ 1 + x suffice. -/
theorem parent_decay {gap : ℝ} (separation : 6000 ≤ gap) :
    Real.exp (-gap/4000) ∈ Set.Icc (0:ℝ) (1/4) := by
  have lower := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp ((1:ℝ)/8)) 12
  rw [← Real.exp_nat_mul] at lower
  have large : 4 ≤ Real.exp (gap/4000) := by
    refine le_trans ?_ (lower.trans (Real.exp_le_exp.mpr ?_))
    · norm_num
    · norm_num
      linarith
  refine ⟨Real.exp_nonneg _, ?_⟩
  rw [neg_div,Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) large

/-- A threshold barrier proved only up to the hypothetical first spike.
No hypothesis about dynamics after a spike or about a lower voltage bound
is needed. The index counts received impulses rather than elapsed ticks. -/
theorem subthreshold_invariant (v q : ℕ → ℝ) (ceiling dose factor : ℝ)
    (start : v 0 ≤ ceiling) (nonneg : 0 ≤ ceiling) (sub : ceiling < 1)
    (stable : factor * ceiling + dose ≤ ceiling)
    (decay : ∀ i, q i ∈ Set.Icc (0:ℝ) factor)
    (prior : ∀ i, (∀ j ≤ i, v j < 1) → v (i+1) ≤ q i * v i + dose) :
    ∀ n, v n ≤ ceiling := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact start
    | succ i =>
      have quiet : ∀ j ≤ i, v j < 1 := fun j h => (ih j (by omega)).trans_lt sub
      have a := mul_le_mul_of_nonneg_left (ih i (by omega)) (decay i).1
      have b := mul_le_mul_of_nonneg_right (decay i).2 nonneg
      linarith [prior i quiet]

theorem silent_child (v gap : ℕ → ℝ) (rest : v 0 = 0)
    (separation : ∀ i, 6000 ≤ gap i)
    (prior : ∀ i, (∀ j ≤ i, v j < 1) →
      v (i+1) ≤ Real.exp (-(gap i)/4000) * v i + 0.4) (n : ℕ) :
    v n ≤ 8/15 ∧ v n < 1 := by
  have bound := subthreshold_invariant v (fun i => Real.exp (-(gap i)/4000)) (8/15) 0.4 (1/4)
    (by rw [rest]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i => parent_decay (separation i)) prior n
  exact ⟨bound,bound.trans_lt (by norm_num)⟩

theorem admissible_dose {dose : ℝ} (pos : 0 ≤ dose) :
    (∃ h : ℝ, 0 ≤ h ∧ h < 1 ∧ h/4 + dose ≤ h) ↔ dose < 3/4 := by
  constructor
  · rintro ⟨h,_,lt,stable⟩
    linarith
  · intro small
    exact ⟨4*dose/3,by linarith,by linarith,by linarith⟩

/-- Tighter comparison motivated by observed arrival gaps in the 0.8
variant. This is a retrospective bound, not a prospective input choice. -/
theorem long_gap_decay {gap : ℝ} (separation : 8000 ≤ gap) :
    Real.exp (-gap/4000) ∈ Set.Icc (0:ℝ) (1/6) := by
  have lower := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp ((1:ℝ)/5)) 10
  rw [← Real.exp_nat_mul] at lower
  have large : 6 ≤ Real.exp (gap/4000) := by
    refine le_trans ?_ (lower.trans (Real.exp_le_exp.mpr ?_))
    · norm_num
    · norm_num
      linarith
  refine ⟨Real.exp_nonneg _, ?_⟩
  rw [neg_div,Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) large

theorem long_gap_child (v gap : ℕ → ℝ) (rest : v 0 = 0)
    (separation : ∀ i, 8000 ≤ gap i)
    (prior : ∀ i, (∀ j ≤ i, v j < 1) →
      v (i+1) ≤ Real.exp (-(gap i)/4000) * v i + 0.8) (n : ℕ) :
    v n ≤ 24/25 ∧ v n < 1 := by
  have bound := subthreshold_invariant v (fun i => Real.exp (-(gap i)/4000)) (24/25) 0.8 (1/6)
    (by rw [rest]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i => long_gap_decay (separation i)) prior n
  exact ⟨bound,bound.trans_lt (by norm_num)⟩

end Research.AESM.PathSelfOrganization
