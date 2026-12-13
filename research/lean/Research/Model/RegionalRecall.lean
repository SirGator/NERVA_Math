import Mathlib

/-!
Two distinct values, both orders and both queries. M records the score
of value a minus that of b. Ties count as errors. Other outputs can
only decrease the number of strict wins. The decomposition concerns
linear output contacts, not the four-way task label.
-/
namespace Research.RegionalRecall
open Finset

abbrev Scores := Bool → Bool → ℤ

def cross (m : Scores) : ℤ :=
  m false false - m false true - m true false + m true true

def separate (m : Scores) := ∃ h q : Bool → ℤ, ∀ i j, m i j = h i + q j

def correct (m : Scores) :=
  0 < m false false ∧ m false true < 0 ∧ m true false < 0 ∧ 0 < m true true

def count (m : Scores) : ℕ :=
  (if 0 < m false false then 1 else 0) +
  (if m false true < 0 then 1 else 0) +
  (if m true false < 0 then 1 else 0) +
  (if 0 < m true true then 1 else 0)

theorem split_iff (m : Scores) : separate m ↔ cross m = 0 := by
  constructor
  · rintro ⟨h,q,he⟩
    simp only [cross,he]
    ring
  · intro hm
    refine ⟨fun i => m i false,fun j => m false j - m false false,?_⟩
    unfold cross at hm
    intro i j
    cases i <;> cases j <;> dsimp <;> omega

theorem perfect_iff (m : Scores) : count m = 4 ↔ correct m := by
  unfold count correct
  split_ifs <;> omega

theorem contrast_bound {m : Scores} (h : correct m) : 4 ≤ cross m := by
  unfold cross
  unfold correct at h
  omega

theorem additive_bound {m : Scores} (h : separate m) : count m ≤ 3 := by
  have hh := (split_iff m).mp h
  unfold cross at hh
  unfold count
  split_ifs <;> omega

theorem additive_sharp : ∃ m : Scores, separate m ∧ count m = 3 := by
  refine ⟨fun i j => (if i then -2 else 0) + (if j then -1 else 1),?_,?_⟩
  · rw [split_iff]
    decide
  · decide

theorem cue_only (q : Bool → ℤ) : count (fun _ j => q j) ≤ 2 := by
  unfold count
  dsimp
  split_ifs <;> omega

theorem history_only (h : Bool → ℤ) : count (fun i _ => h i) ≤ 2 := by
  unfold count
  dsimp
  split_ifs <;> omega

theorem cross_insufficient : ∃ m : Scores, 4 ≤ cross m ∧ ¬ correct m := by
  refine ⟨fun i j => if i || j then 0 else 4,?_⟩
  unfold correct
  decide

theorem strict_difference {Y : Type} (out : Bool → Bool → Y → ℤ) (a b : Y) (ne : a ≠ b)
    (wins : ∀ i j, ∀ k ≠ (if i = j then a else b), out i j k < out i j (if i = j then a else b)) :
    correct (fun i j => out i j a - out i j b) := by
  have ff := wins false false b (by simpa using ne.symm)
  have ft := wins false true a (by simpa using ne)
  have tf := wins true false a (by simpa using ne)
  have tt := wins true true b (by simpa using ne.symm)
  simp at ff ft tf tt
  unfold correct
  dsimp
  omega

section Interaction
variable {V : Type}

/-- Response is a conjunction when h and q take binary values. -/
def mixed (s : Finset V) (w : V → ℤ) (h q : Bool → V → ℤ) : Scores :=
  fun i j => ∑ v ∈ s, w v * h i v * q j v

theorem mixed_cross (s : Finset V) (w : V → ℤ) (h q : Bool → V → ℤ) :
    cross (mixed s w h q) =
      ∑ v ∈ s, w v * (h false v - h true v) * (q false v - q true v) := by
  unfold cross mixed
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem informative {s : Finset V} {w : V → ℤ} {h q : Bool → V → ℤ}
    (wins : correct (mixed s w h q)) :
    ∃ v ∈ s, w v ≠ 0 ∧ h false v ≠ h true v ∧ q false v ≠ q true v := by
  have hm := contrast_bound wins
  rw [mixed_cross] at hm
  by_contra! no
  have zero : ∑ v ∈ s, w v * (h false v - h true v) * (q false v - q true v) = 0 := by
    apply sum_eq_zero
    intro v hv
    by_cases hw : w v = 0
    · simp [hw]
    by_cases hh : h false v = h true v
    · simp [hh]
    simp [no v hv hw hh]
  omega

noncomputable def incoming (g : V → Finset V) (spikes : Bool → V → Prop) (i : Bool) (v : V) : ℤ :=
  by classical exact if ∃ u ∈ g v, spikes i u then 1 else 0

theorem source_needed {g : V → Finset V} {spikes : Bool → V → Prop} {v : V}
    (h : incoming g spikes false v ≠ incoming g spikes true v) :
    ∃ u ∈ g v, ¬ (spikes false u ↔ spikes true u) := by
  classical
  by_contra! no
  have he : (∃ u ∈ g v, spikes false u) ↔ ∃ u ∈ g v, spikes true u := by
    constructor
    · rintro ⟨u,hu,hs⟩
      exact ⟨u,hu,(no u hu).mp hs⟩
    · rintro ⟨u,hu,hs⟩
      exact ⟨u,hu,(no u hu).mpr hs⟩
  exact h (by simp only [incoming,he])

theorem crossing_needed {P : Type} (part : V → P)
    {g : V → Finset V} {spikes : Bool → V → Prop} {s : Finset V} {w : V → ℤ} {q : Bool → V → ℤ}
    (same : ∀ v ∈ s, w v ≠ 0 → q false v ≠ q true v →
      ∀ u ∈ g v, part u = part v → (spikes false u ↔ spikes true u))
    (wins : correct (mixed s w (incoming g spikes) q)) :
    ∃ v ∈ s, ∃ u ∈ g v, part u ≠ part v ∧ ¬ (spikes false u ↔ spikes true u) := by
  obtain ⟨v,hv,hw,hh,hq⟩ := informative wins
  obtain ⟨u,hu,hs⟩ := source_needed hh
  exact ⟨v,hv,u,hu,fun h => hs (same v hv hw hq u hu h),hs⟩

theorem coincidence (threshold current : ℕ) (h : 2 ≤ threshold) (cue : Bool) :
    threshold ≤ min (threshold - 1) current + (if cue then threshold - 1 else 0) ↔
      cue = true ∧ 0 < current := by
  cases cue <;> simp <;> omega

end Interaction

/-- Four mixed detectors are sufficient. This witness has no claim to emergence. -/
def indicator (i : Bool) (v : Bool × Bool) : ℤ := if i = v.1 then 1 else 0

def witness := mixed univ (fun v => if v.1 = v.2 then 1 else -1) indicator
    (fun j v => if j = v.2 then 1 else 0)

theorem all_four : correct witness := by
  unfold correct
  decide


section Stability

variable {V : Type}

/-- Source count is left abstract so the same certificate applies with
or without repeated inputs, provided the count function is fixed. -/
def update (inputs : (V → Bool) → V → ℕ) (level : V → ℕ) (x : V → Bool) (v : V) :=
  decide (level v ≤ inputs x v)

def holds (inputs : (V → Bool) → V → ℕ) (level : V → ℕ) (x : V → Bool) :=
  ∀ v, if x v then level v ≤ inputs x v else inputs x v < level v

theorem fixed_iff (inputs : (V → Bool) → V → ℕ) (level : V → ℕ) (x : V → Bool) :
    update inputs level x = x ↔ holds inputs level x := by
  rw [funext_iff]
  unfold holds
  apply forall_congr'
  intro v
  cases h : x v <;> simp [update]

theorem fixed_future {S : Type} {step : S → S} {x : S} {n : ℕ}
    (h : step (step^[n] x) = step^[n] x) (t : ℕ) :
    step^[n+t] x = step^[n] x := by
  rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_fixed h]

theorem recall_future {S Q Y : Type} {step : S → S} {x : S} {n : ℕ}
    (out : S → Q → Y) (q : Q) (t : ℕ)
    (h : step (step^[n] x) = step^[n] x) :
    out (step^[n+t] x) q = out (step^[n] x) q := by
  rw [fixed_future h]

theorem erased {S Q Y : Type} {step : S → S} {x y : S} {n : ℕ}
    (h : step^[n] x = step^[n] y) (out : S → Q → Y) (q : Q) (t : ℕ) :
    out (step^[n+t] x) q = out (step^[n+t] y) q := by
  rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_add_apply,h]

theorem distinguish {S Q Y : Type} {step : S → S} {x y : S} {n : ℕ}
    (out : S → Q → Y) (q : Q) (t : ℕ)
    (ne : out (step^[n+t] x) q ≠ out (step^[n+t] y) q) :
    step^[n] x ≠ step^[n] y := fun h => ne (erased h out q t)

theorem constant_fixed {S : Type} (x y : S) (n : ℕ) :
    (fun _ : S => x)^[n+1] y = x := by
  rw [Function.iterate_succ_apply']

def safe (active : Bool) (t c : ℕ) :=
  if active then t+1 ≤ c else c+1 < t

theorem robust_iff (active : Bool) (t c : ℕ) (pos : 0 < t) :
    safe active t c ↔ ∀ d : ℕ, d ≤ c+1 → c ≤ d+1 → decide (t ≤ d) = active := by
  cases active
  · simp [safe]
    constructor
    · intro h d hd _
      omega
    · intro h
      exact h (c+1) (by omega) (by omega)
  · simp [safe]
    constructor
    · intro h d _ hd
      omega
    · intro h
      have := h (c-1) (by omega) (by omega)
      omega

theorem robust_state (inputs alt : (V → Bool) → V → ℕ) (level : V → ℕ)
    (x : V → Bool) (pos : ∀ v, 0 < level v) (h : ∀ v, safe (x v) (level v) (inputs x v))
    (bounds : ∀ v, alt x v ≤ inputs x v + 1 ∧ inputs x v ≤ alt x v + 1) :
    update alt level x = x := by
  funext v
  exact (robust_iff _ _ _ (pos v)).mp (h v) _ (bounds v).1 (bounds v).2

def cost (errors weak : ℕ) := 4 * errors + weak

theorem cost_zero (e w : ℕ) : cost e w = 0 ↔ e = 0 ∧ w = 0 := by
  unfold cost
  omega

theorem cost_tradeoff {e w e' w' : ℕ} (h : cost e' w' ≤ cost e w) (up : e < e') :
    w' + 4 ≤ w := by
  unfold cost at h
  omega

theorem calibration_bound {V : Type} (s : Finset V) (before after : V → ℕ)
    (localBound : ∀ v ∈ s, after v ≤ before v) :
    ∑ v ∈ s, after v ≤ ∑ v ∈ s, before v :=
  sum_le_sum localBound

theorem robust_future (inputs : (V → Bool) → V → ℕ) (level : V → ℕ)
    (x : V → Bool) (pos : ∀ v, 0 < level v)
    (h : ∀ v, safe (x v) (level v) (inputs x v))
    (noise : ℕ → (V → Bool) → V → ℕ)
    (bounds : ∀ i v, noise i x v ≤ inputs x v + 1 ∧ inputs x v ≤ noise i x v + 1)
    (run : ℕ → V → Bool) (start : run 0 = x)
    (step : ∀ i, run (i+1) = update (noise i) level (run i)) (t : ℕ) : run t = x := by
  induction t with
  | zero => exact start
  | succ i ih =>
    rw [step,ih]
    exact robust_state inputs (noise i) level x pos h (bounds i)

end Stability

section Controls

/-- Each pair of histories exchanges the presynaptic signal, including
the case where the two histories were already identical. -/
theorem equal_totals {I : Type} [Fintype I] (p : Equiv.Perm I) (drive : I → ℕ) :
    ∑ i, drive (p i) = ∑ i, drive i := Equiv.sum_comp p drive

def joint (earlyInner earlyOuter lateInner lateOuter : ℤ) :=
  min (earlyOuter - earlyInner) (lateInner - lateOuter)

theorem both_positive (a b c d : ℤ) : 0 < joint a b c d ↔ a < b ∧ d < c := by
  unfold joint
  omega

theorem pooled_insufficient : ∃ a b c d : ℤ,
    b - a + (c - d) > 0 ∧ joint a b c d < 0 ∧ 0 < c - d := by
  exact ⟨7,6,8,2,by decide⟩

theorem exchange_limit (inner outer x : ℕ) (hi : x ≤ inner) (ho : x ≤ outer) :
    2*x ≤ inner + outer ∧ x ≤ min inner outer := by
  omega

end Controls

end Research.RegionalRecall
