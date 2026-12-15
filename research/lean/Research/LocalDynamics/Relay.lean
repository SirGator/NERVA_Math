module

public import Research.Scaling.Feedback

@[expose] public section

/-! LR-0084. A relay receives two competing drives and local context.
A selected channel must clear a threshold and win strictly. -/
namespace Research.LocalDynamics.Relay

def passes (θ a b : ℝ) := θ ≤ a ∧ b < a

theorem shared_gain {a b g θ : ℝ} (positive : 0 < g) :
    passes θ (g*a) (g*b) ↔ θ/g ≤ a ∧ b < a := by
  rw [passes,Scaling.Feedback.no_inversion _ _ _ positive,
    div_le_iff₀ positive, mul_comm a g]

/-- Add opposite biases u and v, while keeping both sensory drives fixed. -/
theorem reversal (θ a b u v : ℝ) :
    passes θ (a+u) (b-u) ∧ passes θ (b+v) (a-v) ↔
      θ-a ≤ u ∧ θ-b ≤ v ∧ b-a < 2*u ∧ a-b < 2*v := by
  unfold passes
  constructor <;> intro h <;> rcases h with ⟨_,_⟩ <;> grind

/-- The worst perturbation pushes the chosen drive down and its
competitor up. Equality at the detection threshold is allowed. -/
theorem robust_iff {θ a b ε : ℝ} (nonneg : 0 ≤ ε) :
    (∀ x y, |x-a| ≤ ε → |y-b| ≤ ε → passes θ x y) ↔
      θ+ε ≤ a ∧ 2*ε < a-b := by
  constructor
  · intro h
    obtain ⟨hit,win⟩ := h (a-ε) (b+ε) (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith)
    constructor <;> linarith
  · rintro ⟨hit,win⟩ x y xx yy
    obtain ⟨_,_⟩ := abs_le.mp xx
    obtain ⟨_,_⟩ := abs_le.mp yy
    constructor <;> linarith

theorem masking :
    passes 1 1.2 1.1 ∧ ¬ passes 1 (min 1 1.2) (min 1 1.1) := by
  norm_num [passes,min_def]

/-- The contexts swap the winner even when the sensory drive is zero.
Without context the same two channels do not pass either gate. -/
theorem context_only (θ : ℝ) (pos : 0 < θ) :
    ∃ channels : Bool → ℝ × ℝ,
      (∀ c, (channels c).1 + (channels c).2 = 0) ∧
      passes θ (channels true).1 (channels true).2 ∧
      passes θ (channels false).2 (channels false).1 ∧ ¬passes θ 0 0 := by
  refine ⟨fun c => if c then (θ,-θ) else (-θ,θ),?_,?_⟩
  · intro c; cases c <;> simp
  · simp [passes]; linarith

theorem common_inhibition (θ a b h : ℝ) :
    passes θ (a-h) (b-h) ↔ passes (θ+h) a b := by
  unfold passes
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

end Research.LocalDynamics.Relay
