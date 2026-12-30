import Token.Stability.ContextPair

/-!
# Effects of two adjacent positions on the next output

Four trajectories begin from one history. The stimuli differ only at two
positions. The continuation up to the measured decision is held fixed.
All four gaps use the same orientation, output A minus output B.
The identities allow arbitrary interactions between the two input events.
-/
namespace NERVA.Token.OrderedPair

open DirectPorts

noncomputable section

structure Gaps where
  aa : ℝ
  bb : ℝ
  ab : ℝ
  ba : ℝ

namespace Gaps

variable (g : Gaps)

/-- Average effect of changing the earlier input from B to A. -/
def earlier : ℝ := (g.aa + g.ab - g.ba - g.bb) / 2

/-- Average effect of changing the later input from B to A. -/
def later : ℝ := (g.aa + g.ba - g.ab - g.bb) / 2

theorem repeated : g.earlier + g.later = g.aa - g.bb := by
  unfold earlier later
  ring

theorem exchanged : g.earlier - g.later = g.ab - g.ba := by
  unfold earlier later
  ring

theorem unordered : g.earlier = g.later ↔ g.ab = g.ba := by
  rw [← sub_eq_zero, exchanged, sub_eq_zero]

/-- At fixed contrast, the mean offset between outputs consumes part
of the available margin. The same test applies to a positive safety gap. -/
theorem margins (δ : ℝ) :
    δ < g.ab ∧ δ < -g.ba ↔ 2 * δ + |g.ab + g.ba| < g.earlier - g.later := by
  rw [exchanged]
  constructor
  · rintro ⟨p,q⟩
    rw [add_comm, ← lt_sub_iff_add_lt, abs_lt]
    constructor <;> linarith
  · rw [add_comm, ← lt_sub_iff_add_lt, abs_lt]
    rintro ⟨p,q⟩
    constructor <;> linarith

/-- Even an oracle restricted to a shared scalar preference cannot fix
a reversed or vanishing position effect. This is a feasibility bound. -/
theorem shared_preference (δ : ℝ) :
    (∃ c : ℝ, δ < g.ab + c ∧ δ < -(g.ba + c)) ↔ 2 * δ < g.earlier - g.later := by
  rw [exchanged]
  constructor
  · rintro ⟨c,p,q⟩
    linarith
  · intro h
    refine ⟨-(g.ab + g.ba) / 2, ?_, ?_⟩ <;> linarith

/-- An arbitrarily large repeated-symbol effect is compatible with no
ability to tell the two orders apart at the measured outputs. -/
theorem repetition_alone (r : ℝ) :
    ∃ h : Gaps, h.earlier + h.later = r ∧ h.ab = h.ba := by
  refine ⟨⟨r, 0, 0, 0⟩, ?_, rfl⟩
  rw [repeated]
  exact sub_zero r

end Gaps

variable {V : Type} (aa bb ab ba : V → ℝ) (a b : V)

def fromScores : Gaps :=
  ⟨aa a - aa b, bb a - bb b, ab a - ab b, ba a - ba b⟩

theorem order_contrast :
    (fromScores aa bb ab ba a b).earlier - (fromScores aa bb ab ba a b).later =
      ContextPair.contrast ab ba a b := by
  rw [Gaps.exchanged]
  unfold ContextPair.contrast
  simp only [fromScores]
  ring

theorem both_unique [Fintype V] [DecidableEq V] (different : a ≠ b) :
    StrictTopK Finset.univ {a} 1 ab ∧ StrictTopK Finset.univ {b} 1 ba ↔
      |(ab a - ab b) + (ba a - ba b)| <
        (fromScores aa bb ab ba a b).earlier - (fromScores aa bb ab ba a b).later ∧
        ∀ j, j ≠ a → j ≠ b → ab j < ab a ∧ ba j < ba b := by
  rw [order_contrast, ContextPair.winners_iff ab ba a b different,
    show (ab a - ab b) - (ba b - ba a) = (ab a - ab b) + (ba a - ba b) by ring]

theorem confidence [Fintype V] {T : ℝ} (pos : 0 < T) (different : a ≠ b)
    (h : (fromScores aa bb ab ba a b).earlier ≤ (fromScores aa bb ab ba a b).later) :
    probability T ab a * probability T ba b ≤ 1 / 4 := by
  apply ContextPair.nonpositive_bound ab ba a b pos different
  rw [← order_contrast aa bb]
  exact sub_nonpos.mpr h

end
end NERVA.Token.OrderedPair
