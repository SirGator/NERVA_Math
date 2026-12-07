import Mathlib

/-!
# Contraction, attractors and Lyapunov functions

Sources / inspiration: MATHLIB, FADING, HOPFIELD.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.Mathematics.Dynamics

def iterate (f : S → S) : ℕ → S → S
  | 0, x => x
  | n+1, x => f (iterate f n x)

def Fixed (f : S → S) (x : S) : Prop := f x = x

def ForwardInvariant (f : S → S) (A : Set S) : Prop := ∀ x ∈ A, f x ∈ A

def Contracting [PseudoMetricSpace S] (f : S → S) (q : ℝ) : Prop :=
  0 ≤ q ∧ q < 1 ∧ ∀ x y, dist (f x) (f y) ≤ q * dist x y

def PersistentSeparation [PseudoMetricSpace S] (f : S → S) (x y : S) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ n, δ ≤ dist (iterate f n x) (iterate f n y)

def LyapunovNonincrease (f : S → S) (energy : S → ℝ) : Prop := ∀ x, energy (f x) ≤ energy x

def AttractedTo [PseudoMetricSpace S] (f : S → S) (x a : S) : Prop :=
  Filter.Tendsto (fun n => dist (iterate f n x) a) Filter.atTop (nhds 0)

def Basin [PseudoMetricSpace S] (f : S → S) (a : S) : Set S := {x | AttractedTo f x a}

theorem fixed_iterate (f : S → S) (x : S) (h : Fixed f x) (n : ℕ) : iterate f n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => change f (iterate f n x) = x; rw [ih]; exact h

theorem invariant_iterate (f : S → S) (A : Set S) (h : ForwardInvariant f A)
    (x : S) (hx : x ∈ A) (n : ℕ) : iterate f n x ∈ A := by
  induction n with
  | zero => exact hx
  | succ n ih => exact h _ ih

theorem contraction_bound [PseudoMetricSpace S] (f : S → S) (q : ℝ) (h : Contracting f q)
    (x y : S) (n : ℕ) : dist (iterate f n x) (iterate f n y) ≤ q^n * dist x y := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    calc
      dist (iterate f (n+1) x) (iterate f (n+1) y) ≤ q * dist (iterate f n x) (iterate f n y) := h.2.2 _ _
      _ ≤ q * (q^n * dist x y) := mul_le_mul_of_nonneg_left ih h.1
      _ = q^(n+1) * dist x y := by ring

theorem two_fixed_points_not_contracting [MetricSpace S] (f : S → S) (q : ℝ)
    (h : Contracting f q) (a b : S) (ha : Fixed f a) (hb : Fixed f b) : a = b := by
  have hh := h.2.2 a b
  change f a = a at ha; change f b = b at hb
  rw [ha,hb] at hh
  have hz : dist a b = 0 := by
    by_contra hne
    have hd : 0 < dist a b := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
    nlinarith [mul_pos (sub_pos.mpr h.2.1) hd]
  exact dist_eq_zero.mp hz

theorem lyapunov_iterate (f : S → S) (E : S → ℝ) (h : LyapunovNonincrease f E) (x : S) (n : ℕ) :
    E (iterate f n x) ≤ E x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_trans (h _) ih

def FadingMemoryClaim [PseudoMetricSpace S] (f : S → S) (q : ℝ) : Prop :=
  Contracting f q → ∀ x y, Filter.Tendsto (fun n => dist (iterate f n x) (iterate f n y)) Filter.atTop (nhds 0)

def NoPersistentSeparationClaim [PseudoMetricSpace S] (f : S → S) (q : ℝ) : Prop :=
  Contracting f q → ∀ x y δ, ¬ PersistentSeparation f x y δ

def RobustBasinTarget [MetricSpace S] (f : S → S) (a : S) (r : ℝ) : Prop := 0 < r ∧ Metric.ball a r ⊆ Basin f a

end Knowledge.Mathematics.Dynamics
