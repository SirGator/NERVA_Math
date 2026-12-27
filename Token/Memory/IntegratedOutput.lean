import Token.Memory.ContinuousDynamics

/-!
# H99 · Integrated output and external observation

All variants retain the internal output population. Its activity, before any
external decoding, can affect the backbone. A tick updates both populations
from the same old state. Comparisons of observation rules hold the drives
fixed, including any tokens supplied by an external generation loop.
-/

namespace NERVA.Token.IntegratedOutput

open ContinuousDynamics

noncomputable section

abbrev Activity (O : Type) := O → ℝ

/-- H contains the remaining network state. The third argument of backbone is
the only path from the old output activity into the next backbone state. -/
structure Network (H X O : Type) where
  backbone : H → X → Activity O → H
  drive : H → X → Activity O → Activity O
  activate : Activity O → Activity O
  feedback : ℝ
  inhibition : Matrix O O ℝ
  strength : ℝ

namespace Network

variable {H X O V : Type} [Fintype O] (m : Network H X O)

def step (s : H × Activity O) (x : X) : H × Activity O :=
  (m.backbone s.1 x (m.feedback • s.2),
   m.activate (m.drive s.1 x s.2 - m.strength • m.inhibition.mulVec s.2))

def observe {Y : Type} (head : Activity O → Y) : System (H × Activity O) X Y :=
  ⟨m.step, fun s => head s.2⟩

/-- A. The affine parameters only act on the readout features. -/
def affine (features : Activity O → Activity O) (W : Matrix V O ℝ) (b : Activity V) :=
  m.observe fun o => W.mulVec (features o) + b

/-- B. One output neuron per score, optionally centered or scaled. -/
def direct (features : Activity O → Activity O) := m.observe features

/-- C. A fixed matrix decodes the distributed activity. -/
def distributed (features : Activity O → Activity O) (D : Matrix V O ℝ) :=
  m.observe fun o => D.mulVec (features o)

theorem identity_decoder [DecidableEq O] (features : Activity O → Activity O) :
    m.distributed features (1 : Matrix O O ℝ) = m.direct features := by
  simp [distributed, direct]

/-- A fixed decoder hides precisely the feature differences in its kernel. -/
theorem same_decoding (features : Activity O → Activity O) (D : Matrix V O ℝ)
    (s t : H × Activity O) :
    (m.distributed features D).read s = (m.distributed features D).read t ↔
      D.mulVec (features s.2 - features t.2) = 0 := by
  rw [Matrix.mulVec_sub, sub_eq_zero]
  rfl

/-- Every prefix has the same full state for any two external heads. -/
theorem same_state {Y Z : Type} (a : Activity O → Y) (b : Activity O → Z)
    (s : H × Activity O) (events : List (Event X)) :
    ((m.observe a).run s events).1 = ((m.observe b).run s events).1 := by
  rw [System.final_state, System.final_state]
  rfl

/-- Without feedback, different initial output histories cannot perturb the
backbone along any common input sequence, even with recurrent inhibition. -/
theorem no_feedback (off : m.feedback = 0) (xs : List X) (s t : H × Activity O)
    (same : s.1 = t.1) : (xs.foldl m.step s).1 = (xs.foldl m.step t).1 := by
  induction xs generalizing s t with
  | nil => exact same
  | cons x xs ih =>
    apply ih
    simp [step, off, same]

/-- Changing only feedback can affect the first backbone update immediately.
The output population first sees this change on the next tick. -/
theorem feedback_delay (s : H × Activity O) (x y : X) :
    let off := { m with feedback := 0 }
    let a := m.step s x
    let b := off.step s x
    a.2 = b.2 ∧ (Function.Injective m.activate →
      ((m.step a y).2 ≠ (off.step b y).2 ↔ m.drive a.1 y a.2 ≠ m.drive b.1 y a.2)) := by
  refine ⟨rfl, fun injective => ?_⟩
  simp only [step, ne_eq, injective.eq_iff, sub_left_inj]

end Network
end
end NERVA.Token.IntegratedOutput
