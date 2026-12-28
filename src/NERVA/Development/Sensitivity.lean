import NERVA.Dynamics.DriveRange

/-!
# Local adaptation of a receptor contact

For a fixed positive release x, an active observation drives the next
cell to u = w x. Silence contributes zero. The normalized pairing step
uses the slope of that cell's own outgoing signal. The bound below
requires a starting amplitude on the rising branch. A silent batch
preserves the weight and gives no strict progress guarantee.
-/
namespace NERVA.Development.Sensitivity
open Real NERVA.Dynamics.DriveRange
noncomputable section

/-- Slope in units of incoming current. -/
def rate (u : ℝ) := deriv output u

/-- Scale of an update to u when the active fraction is p. -/
def fraction (x p ε : ℝ) := p*x^2 / (p*x^2 + ε)

/-- Weight before projection. -/
def update (w x p ε : ℝ) := w + p*x*rate (w*x) / (p*x^2 + ε)

theorem transfer (w x p ε : ℝ) :
    update w x p ε * x = w*x + fraction x p ε * rate (w*x) := by
  unfold update fraction
  ring

@[simp] theorem silent (w x ε : ℝ) : update w x 0 ε = w := by simp [update]

theorem between {x p ε : ℝ} (hp : 0 ≤ p) (hε : 0 < ε) :
    0 ≤ fraction x p ε ∧ fraction x p ε < 1 := by
  unfold fraction
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).mpr (by linarith)

theorem bounds {u : ℝ} (lo : 0 ≤ u) (hi : u ≤ 4) :
    (4-u)/8 ≤ rate u ∧ rate u ≤ (4-u)/2 := by
  let z := 2-u/2
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have lower : (1:ℝ)/2 ≤ sigmoid z := by
    have h := sigmoid_le hz
    norm_num [sigmoid] at h ⊢
    exact h
  have upper : sigmoid z - 1/2 ≤ z/4 := by
    rcases hz.eq_or_lt with h|h
    · norm_num [← h, sigmoid]
    obtain ⟨c, _, eq⟩ := exists_hasDerivAt_eq_slope sigmoid
      (fun r => sigmoid r * (1-sigmoid r)) h continuous_sigmoid.continuousOn
      (fun r _ => hasDerivAt_sigmoid r)
    have hq : (sigmoid z - sigmoid 0) / (z-0) ≤ 1/4 := by
      rw [← eq]
      nlinarith [sq_nonneg (sigmoid c - 1/2)]
    have := (div_le_iff₀ (sub_pos.mpr h)).mp hq
    rw [show sigmoid 0 = 1/2 by norm_num [sigmoid]] at this
    linarith
  have a : (4-u)/4 ≤ 1-u/2*(1-sigmoid z) := by
    nlinarith
  have b : 1-u/2*(1-sigmoid z) ≤ (4-u)/2 := by
    have h : sigmoid z - 1/2 ≤ (4-u)/8 := by dsimp [z] at *; linarith
    nlinarith [mul_le_mul_of_nonneg_left h lo, sq_nonneg (4-u)]
  unfold rate
  rw [(slope u).deriv]
  constructor
  · calc
      _ = 1/2*((4-u)/4) := by ring
      _ ≤ _ := mul_le_mul lower a (by linarith) (sigmoid_pos _).le
  · calc
      _ ≤ 1 * ((4-u)/2) := mul_le_mul (sigmoid_lt_one _).le b (by linarith) zero_le_one
      _ = _ := one_mul _

/-- A nonzero active fraction contracts the error below the peak.
At the peak, or with a silent batch, no change is needed. -/
theorem step {w x p ε : ℝ} (hp : 0 ≤ p) (hε : 0 < ε)
    (lo : 0 ≤ w*x) (hi : w*x ≤ 4) :
    w*x ≤ update w x p ε * x ∧ update w x p ε * x ≤ 4 ∧
    4 - update w x p ε * x ≤ (1-fraction x p ε / 8)*(4-w*x) := by
  rw [transfer]
  obtain ⟨f0, f1⟩ := between (x:=x) hp hε
  obtain ⟨s0, s1⟩ := bounds lo hi
  have ne : 0 ≤ rate (w*x) := by linarith
  refine ⟨le_add_of_nonneg_right (mul_nonneg f0 ne), ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right f1.le ne]
  · linarith [mul_le_mul_of_nonneg_left s0 f0]

/-- The nonnegative weight cap is inert for a sufficiently large
cap and an initial drive on the rising branch. -/
theorem clip {w x p ε cap : ℝ} (hp : 0 ≤ p) (hε : 0 < ε) (hx : 0 < x)
    (lo : 0 ≤ w*x) (hi : w*x ≤ 4) (hc : 4 ≤ cap*x) :
    min cap (max 0 (update w x p ε)) = update w x p ε := by
  obtain ⟨h, h', _⟩ := step hp hε lo hi
  have h0 : 0 ≤ update w x p ε := by
    apply le_of_mul_le_mul_right _ hx
    simpa using lo.trans h
  rw [max_eq_right h0, min_eq_right (le_of_mul_le_mul_right (h'.trans hc) hx)]

/-- Iteration over arbitrary windows, including dark windows. -/
def evolve (x ε : ℝ) (w : ℝ) : List ℝ → ℝ
  | [] => w
  | p :: ps => evolve x ε (update w x p ε) ps

def retention (x ε : ℝ) : List ℝ → ℝ
  | [] => 1
  | p :: ps => (1 - fraction x p ε / 8) * retention x ε ps

theorem trajectory {x ε : ℝ} (hε : 0 < ε) (ps : List ℝ) (valid : ∀ p ∈ ps, 0 ≤ p)
    {w : ℝ} (lo : 0 ≤ w*x) (hi : w*x ≤ 4) :
    0 < retention x ε ps ∧ w*x ≤ evolve x ε w ps * x ∧ evolve x ε w ps * x ≤ 4 ∧
    4 - evolve x ε w ps * x ≤ retention x ε ps * (4-w*x) := by
  induction ps generalizing w with
  | nil => simp [retention, evolve, hi]
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp valid
    obtain ⟨m, b, e⟩ := step hp hε lo hi
    obtain ⟨r, l, u, v⟩ := ih ht (lo.trans m) b
    have nonneg : 0 < 1-fraction x p ε / 8 := by
      linarith [(between (x:=x) hp hε).2]
    refine ⟨mul_pos nonneg r, m.trans l, u, v.trans ?_⟩
    rw [retention, mul_comm (1 - _), mul_assoc]
    exact mul_le_mul_of_nonneg_left e r.le

theorem strict {w x p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) (hx : 0 < x)
    (lo : 0 ≤ w*x) (hi : w*x < 4) : w < update w x p ε := by
  have pos : 0 < fraction x p ε := by unfold fraction; positivity
  have gap := mul_pos pos (sub_pos.mpr hi)
  apply lt_of_mul_lt_mul_right _ hx.le
  linarith [(step hp.le hε lo hi.le).2.2]

end
end NERVA.Development.Sensitivity
