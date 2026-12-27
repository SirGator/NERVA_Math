import NERVA.Dynamics.SignalDelay
import Token.Memory.DirectPorts

/-!
# Response time of a direct token output

Couple two runs at the instant before a changed token, with the entire
past state identical. The inputs may then differ at any number of ports.
The statement concerns dependence on this new input, with no restriction
on how strongly the output already depends on the earlier context.
-/

namespace NERVA.Token.DirectPorts

open NERVA.Development.RelayPaths
open NERVA.Dynamics.SignalDelay

variable {V N H S X : Type} {E : Edges N}
  {x y : ℕ → N → X} {h g : ℕ → N → H} {s r : ℕ → N → N → S}

private theorem short_path {i j : N} {k : ℕ} (p : Within E i k j) (b : k ≤ 1) :
    i = j ∨ E i j := by
  cases p with
  | start => exact .inl rfl
  | @pad k a q =>
    have : k = 0 := by omega
    subst k
    cases q
    exact .inl rfl
  | @step k a z q e =>
    have : k = 0 := by omega
    subst k
    cases q
    exact .inr e

/-- Two steps cannot transmit a new drive across a hidden region. -/
theorem Wiring.early_equal (w : Wiring V N)
    (hidden : ∀ a b, ¬ E (w.port (.inl a)) (w.port (.inr b)))
    (m : Coupled E x y h g s r)
    (drive : ∀ d i, x d i ≠ y d i → ∃ a : V, i = w.port (.inl a))
    {t : ℕ} (early : t ≤ 2) (b : V) :
    h t (w.port (.inr b)) = g t (w.port (.inr b)) := by
  cases t with
  | zero => exact m.cells _
  | succ u =>
    by_contra changed
    obtain ⟨i,k,⟨a,rfl⟩,le,p⟩ := m.source drive changed
    rcases short_path p (by omega) with same | edge
    · cases w.port.injective same
    · exact hidden a b edge

/-- A deterministic output nonlinearity and common temperature cannot
recover the missing dependency. In particular this applies to any
projection of the cell state onto the neuron's observable activity. -/
theorem Wiring.early_distribution [Fintype V] (w : Wiring V N)
    (hidden : ∀ a b, ¬ E (w.port (.inl a)) (w.port (.inr b)))
    (m : Coupled E x y h g s r)
    (drive : ∀ d i, x d i ≠ y d i → ∃ a : V, i = w.port (.inl a))
    {t : ℕ} (early : t ≤ 2) (activity : H → ℝ) (temperature : ℝ) :
    probability temperature (w.outputs (activity ∘ h t)) =
      probability temperature (w.outputs (activity ∘ g t)) := by
  congr 1
  funext b
  exact congrArg activity (w.early_equal hidden m drive early b)

end NERVA.Token.DirectPorts
