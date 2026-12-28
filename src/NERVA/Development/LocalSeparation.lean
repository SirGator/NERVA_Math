import NERVA.Dynamics.DriveRange

/-!
# Detecting changes by the preceding window of local activity

These are sufficient conditions on measured currents. They do not assume
that the upstream synapse always learns a gain satisfying those conditions.
The comparison threshold is used only during contact development.
-/
namespace NERVA.Development.LocalSeparation
open NERVA.Dynamics.DriveRange
noncomputable section

def band (stimulus : Bool) (u : ℝ) : Prop :=
  if stimulus then u ∈ Set.Icc (14/5 : ℝ) (26/5) else u ∈ Set.Icc (0:ℝ) (1/2)

def release (u : ℝ) := output u / 2

def present (b : Bool) : ℝ := if b then 1 else 0

theorem range {u : ℝ} {b : Bool} (h : band b u) :
    9/10 * present b ≤ release u ∧ release u ≤ 1/4+3/4 * present b := by
  cases b with
  | false =>
    change u ∈ Set.Icc (0:ℝ) (1/2) at h
    have hu : 0 ≤ output u ∧ output u ≤ u := by
      unfold output NERVA.Dynamics.SourceTransfer.signal
      exact ⟨mul_nonneg h.1 (Real.sigmoid_nonneg _),
        mul_le_of_le_one_right h.1 (Real.sigmoid_le_one _)⟩
    simp only [release, present, Bool.false_eq_true, ite_false]
    constructor <;> linarith [h.2]
  | true =>
    change u ∈ Set.Icc (14/5:ℝ) (26/5) at h
    have e := envelope (x:=u/4) (by linarith [h.1]) (by linarith [h.2])
    rw [nominal, show 4*(u/4)=u by ring] at e
    simp only [release, present, ite_true]
    constructor <;> linarith

def separates (θ : ℝ) : Prop := 1/4 < θ ∧ θ < 9/10

theorem classified {u θ : ℝ} {b : Bool} (ok : separates θ) (h : band b u) :
    (θ < release u ↔ b = true) := by
  have v := range h
  cases b <;> simp [present] at v ⊢ <;> linarith [ok.1,ok.2]

/-- At least 18 and at most 55 signals among the last 64 suffice to
separate all following observations in these bands. -/
theorem mean (b : Fin 64 → Bool) (x : Fin 64 → ℝ)
    (hx : ∀ i, band (b i) (x i))
    (count : (∑ i, present (b i)) ∈ Set.Icc (18:ℝ) 55) :
    separates ((∑ i, release (x i)) / 64) := by
  have lo : (∑ i, 9/10 * present (b i)) ≤ ∑ i, release (x i) :=
    Finset.sum_le_sum fun i _ => (range (hx i)).1
  have hi : (∑ i, release (x i)) ≤ ∑ i, (1/4 + 3/4 * present (b i)) :=
    Finset.sum_le_sum fun i _ => (range (hx i)).2
  rw [← Finset.mul_sum] at lo
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hi
  norm_num at hi
  constructor <;> linarith [count.1,count.2]

/-- One observed low and one high are sufficient for the midpoint,
independent of how often either occurred. -/
theorem midpoint {x y : ℝ} (low : band false x) (high : band true y) :
    separates ((release x + release y)/2) := by
  have a := range low
  have b := range high
  simp [present] at a b
  constructor <;> linarith

/-- Raw values in the prescribed bands also work with a midpoint, with
no knowledge of their scale. -/
theorem raw_midpoint {s x y : ℝ} (hs : 0 < s)
    (low : x ∈ Set.Icc (s/100) (8*s/100)) (high : y ∈ Set.Icc (7*s/10) (13*s/10)) :
    8*s/100 < (x+y)/2 ∧ (x+y)/2 < 7*s/10 := by
  constructor <;> linarith [low.1,low.2,high.1,high.2]

/-- When three quarters of the preceding raw readings were bright, the
mean can miss a genuine input at the lower end of the active range. -/
theorem raw_example {s : ℝ} (hs : 0 < s) :
    7*s/10 < (3*s+s/100)/4 := by linarith

end
end NERVA.Development.LocalSeparation
