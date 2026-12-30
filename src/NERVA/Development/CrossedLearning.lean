module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Separate development from experience in paired neural learning

Rows select the network and development seed. Columns select a complete
experience schedule, including its assessments. Each entry can be a
performance or the change produced by a learning rule under matched
conditions. No independence of outcomes inside the block is assumed.
-/

@[expose] public section

namespace NERVA.Development.CrossedLearning

noncomputable section

/-- Twice the centered coefficient, so the scale is the original difference. -/
def graph (a b c d : ℝ) : ℝ := (a+b-c-d)/2
def experience (a b c d : ℝ) : ℝ := (a-b+c-d)/2
def interaction (a b c d : ℝ) : ℝ := (a-b-c+d)/2
def mean (a b c d : ℝ) : ℝ := (a+b+c+d)/4

variable (a b c d : ℝ)

/-- The diagonal identifies the sum. Only the crossed entries
identify which signed effect contributes more. -/
theorem diagonals :
    graph a b c d + experience a b c d = a-d ∧
    graph a b c d - experience a b c d = b-c := by
  unfold graph experience
  constructor <;> ring

/-- Even imposing zero interaction and keeping both unobserved values
inside the observed interval leaves every convex allocation possible. -/
theorem diagonal_ambiguity (order : d ≤ a) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    ∃ b c : ℝ, (d ≤ b ∧ b ≤ a) ∧ (d ≤ c ∧ c ≤ a) ∧
      interaction a b c d = 0 ∧
      graph a b c d = t * (a-d) ∧
      experience a b c d = (1-t) * (a-d) := by
  have lower := mul_nonneg lo (sub_nonneg.mpr order)
  have upper := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr order)
  refine ⟨d + t * (a-d), a - t * (a-d), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · unfold interaction
    ring
  · unfold graph
    ring
  · unfold experience
    ring

/-- An average advantage can fail under a change in experience.
Its exact safety margin subtracts the magnitude of the interaction. -/
theorem robust_graph (m : ℝ) :
    (m ≤ a-c ∧ m ≤ b-d) ↔ m + |interaction a b c d| ≤ graph a b c d := by
  rw [← le_sub_iff_add_le', abs_le]
  unfold interaction graph
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

theorem robust_experience (m : ℝ) :
    (m ≤ a-b ∧ m ≤ c-d) ↔ m + |interaction a b c d| ≤ experience a b c d := by
  rw [← le_sub_iff_add_le', abs_le]
  unfold interaction experience
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

/-- The three contrasts account for the entire centered energy of a
block. Their signs can cancel across blocks, their energies cannot. -/
theorem centered_energy :
    let μ := mean a b c d
    (a-μ)^2 + (b-μ)^2 + (c-μ)^2 + (d-μ)^2 =
      (graph a b c d)^2 + (experience a b c d)^2 + (interaction a b c d)^2 := by
  dsimp [mean, graph, experience, interaction]
  ring

/-- Best common prediction for a new experience using only the two row
identities. The error decomposes into the unavoidable experience and
interaction terms, plus any error fitting the two row means. -/
theorem graph_only_error (x y : ℝ) :
    (a-x)^2 + (b-x)^2 + (c-y)^2 + (d-y)^2 =
      (experience a b c d)^2 + (interaction a b c d)^2 +
      2*(x-(a+b)/2)^2 + 2*(y-(c+d)/2)^2 := by
  unfold experience interaction
  ring

theorem graph_only_lower_bound (x y : ℝ) :
    (experience a b c d)^2 + (interaction a b c d)^2 ≤
      (a-x)^2 + (b-x)^2 + (c-y)^2 + (d-y)^2 := by
  rw [graph_only_error]
  linarith [sq_nonneg (x-(a+b)/2), sq_nonneg (y-(c+d)/2)]

end

end NERVA.Development.CrossedLearning
