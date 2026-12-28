module

public import NERVA.Development.LocalCircuit

/-!
# Response homeostasis and local decorrelation

For independent balanced binary receptors, a silent origin and a fixed mean,
two zero covariances fully determine the remaining three responses.
These are identities for observations, not a convergence assumption on learning.
-/
@[expose] public section

namespace NERVA.Development.LocalDecorrelation
noncomputable section

/-- Order is silence, A, B, AB. -/
def mean (z a b c : ℝ) : ℝ := (z + a + b + c) / 4

def covA (z a b c : ℝ) : ℝ := (a+c)/4 - mean z a b c/2
def covB (z a b c : ℝ) : ℝ := (b+c)/4 - mean z a b c/2

/-- The responses follow from local moments, including their deviations. -/
theorem reconstruction (z a b c : ℝ) :
    a = 2*mean z a b c - z - 4*covB z a b c ∧
    b = 2*mean z a b c - z - 4*covA z a b c ∧
    c = z + 4*(covA z a b c + covB z a b c) := by
  unfold covA covB mean
  constructor
  · ring
  · constructor <;> ring

/-- A nonzero mean excludes the silent graph. -/
theorem exact {a b c ρ : ℝ} (hm : mean 0 a b c = ρ)
    (ha : covA 0 a b c = 0) (hb : covB 0 a b c = 0) :
    a = 2*ρ ∧ b = 2*ρ ∧ c = 0 := by
  simpa [hm,ha,hb] using reconstruction 0 a b c

/-- A strict decision holds even at nonzero covariance. We only need
upper bounds if the origin is silent and the mean is large enough. -/
theorem robust {a b c threshold ρ ε : ℝ} (hm : ρ ≤ mean 0 a b c)
    (ha : covA 0 a b c ≤ ε) (hb : covB 0 a b c ≤ ε)
    (hs : threshold < 2*ρ - 4*ε) (hd : 8*ε < threshold) :
    threshold < a ∧ threshold < b ∧ c < threshold := by
  obtain ⟨h1,h2,h3⟩ := reconstruction 0 a b c
  constructor
  · linarith
  · constructor <;> linarith

/-- With independent receptors of probabilities p and q, exact zero
covariances mean both marginal conditional means still equal ρ.
When the origin is silent, the joint response now depends on p and q. -/
theorem shifted {p q a b c ρ : ℝ}
    (hm : p*(1-q)*a + (1-p)*q*b + p*q*c = ρ)
    (ha : p*(1-q)*a + p*q*c = p*ρ)
    (hb : (1-p)*q*b + p*q*c = q*ρ) :
    p*q*c = (p+q-1)*ρ := by
  linear_combination ha + hb - hm

/-- With both stimuli too rare, a nonnegative response with silent origin
cannot meet the two decorrelation constraints and a positive set point. -/
theorem sparse_obstruction {p q a b c ρ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p+q < 1) (hr : 0 < ρ) (hc : 0 ≤ c)
    (hm : p*(1-q)*a + (1-p)*q*b + p*q*c = ρ)
    (ha : p*(1-q)*a + p*q*c = p*ρ)
    (hb : (1-p)*q*b + p*q*c = q*ρ) : False := by
  have hn := mul_neg_of_neg_of_pos (sub_neg.mpr h) hr
  rw [← shifted hm ha hb] at hn
  exact hn.not_ge (mul_nonneg (mul_nonneg hp hq) hc)

/-- Homeostasis alone cannot distinguish three identical responses of 2/3
from the desired mean of 1/2. -/
theorem constant_active : mean 0 (2/3) (2/3) (2/3) = 1/2 ∧
    ¬ ((1:ℝ)/2 < 2/3 ∧ (2:ℝ)/3 < 1/2) := by
  norm_num [mean]

/-- Mass of a value of one Bernoulli channel. -/
def mass (p : ℝ) (x : Bool) : ℝ := if x then p else 1-p

/-- Two independent samples of each of two independent channels.
At a simultaneous change, the previous state is uniquely determined by the
current one. The unconditional mass of each such direction is the same. -/
def changeMass (p q : ℝ) (x y : Bool) : ℝ :=
  mass p (!x) * mass q (!y) * mass p x * mass q y

theorem symmetry (p q : ℝ) (x y : Bool) :
    changeMass p q x y = p*(1-p)*q*(1-q) := by
  cases x <;> cases y <;> dsimp [changeMass, mass] <;> ring

def changeRate (p q : ℝ) : ℝ :=
  changeMass p q false false + changeMass p q true false +
  changeMass p q false true + changeMass p q true true

theorem rate (p q : ℝ) : changeRate p q = 4*(p*(1-p)*q*(1-q)) := by
  simp only [changeRate, symmetry]
  ring

theorem balanced_change {p q : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hq : 0 < q) (hq' : q < 1) (x y : Bool) :
    changeMass p q x y / changeRate p q = 1/4 := by
  rw [symmetry,rate]
  have hv := mul_pos (mul_pos (mul_pos hp (sub_pos.mpr hp')) hq) (sub_pos.mpr hq')
  apply (div_eq_iff (mul_pos (by norm_num : (0:ℝ) < 4) hv).ne').mpr
  ring

end
end NERVA.Development.LocalDecorrelation
