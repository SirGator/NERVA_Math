import Token.Stability.ContextPair
import Token.Memory.SignalDelay

/-!
# Second output after a feedback intervention

The same two letters in opposite order yield two contexts. At the first
decision each context is continued twice, returning either a or b.
The comparison never assumes that the model got the first letter right.
An analysis of complete free answers must additionally require both
correct first decisions and all later decisions.
-/
namespace NERVA.Token.TokenReturn

open DirectPorts NERVA.Development.RelayPaths NERVA.Dynamics.SignalDelay

noncomputable section
variable {V : Type}

/-- First index for context (ab, ba), second for returned symbol (a, b).
All four observations refer to one elapsed time. -/
structure Trial (V : Type) where
  aa : V → ℝ
  ab : V → ℝ
  ba : V → ℝ
  bb : V → ℝ

variable (q : Trial V) (a b : V)

def gap (z : V → ℝ) (i j : V) := z i - z j

/-- Average effect of changing the context on the relative preference
for the second letter. The two drives get equal weight. -/
def context : ℝ :=
  (gap q.ba a b + gap q.bb a b - gap q.aa a b - gap q.ab a b) / 4

/-- Positive means that returning a symbol favors it over the alternative
relative to returning the alternative, averaged across both contexts. -/
def repetition : ℝ :=
  (gap q.aa a b - gap q.ab a b + gap q.ba a b - gap q.bb a b) / 4

/-- Common preference along the two intended continuations. -/
def bias : ℝ := (gap q.aa a b + gap q.bb a b) / 2

theorem contrast_eq :
    ContextPair.contrast q.aa q.bb b a = 2 * (context q a b - repetition q a b) := by
  unfold ContextPair.contrast context repetition gap
  ring

theorem margin_iff (m : ℝ) :
    m ≤ q.aa b - q.aa a ∧ m ≤ q.bb a - q.bb b ↔
      m + |bias q a b| ≤ context q a b - repetition q a b := by
  rw [← le_sub_iff_add_le', abs_le]
  unfold bias context repetition gap
  constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith

theorem both_iff [Fintype V] [DecidableEq V] (different : a ≠ b) :
    StrictTopK Finset.univ {b} 1 q.aa ∧ StrictTopK Finset.univ {a} 1 q.bb ↔
    |bias q a b| < context q a b - repetition q a b ∧
      ∀ j, j ≠ b → j ≠ a → q.aa j < q.aa b ∧ q.bb j < q.bb a := by
  rw [ContextPair.winners_iff q.aa q.bb b a different.symm, contrast_eq, abs_lt, abs_lt]
  apply and_congr_left
  intro _
  unfold bias gap
  constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith

theorem confidence [Fintype V] [DecidableEq V] {T : ℝ} (pos : 0 < T)
    (different : a ≠ b) (weak : context q a b ≤ repetition q a b) :
    probability T q.aa b * probability T q.bb a ≤ 1/4 := by
  apply ContextPair.nonpositive_bound q.aa q.bb b a pos different.symm
  rw [contrast_eq]
  linarith

theorem no_repetition (left : q.aa = q.ab) (right : q.ba = q.bb) :
    repetition q a b = 0 := by
  simp [repetition, left, right]

/-- At a short delay, each row of a trial is constant under the
direct-port assumptions. The two rows need not equal each other. -/
theorem early_row {N H S X : Type} {E : Edges N}
    {x y : ℕ → N → X} {h g : ℕ → N → H} {s r : ℕ → N → N → S}
    (w : Wiring V N) (hidden : ∀ i j, ¬ E (w.port (.inl i)) (w.port (.inr j)))
    (m : Coupled E x y h g s r)
    (drive : ∀ d i, x d i ≠ y d i → ∃ k : V, i = w.port (.inl k))
    {t : ℕ} (early : t ≤ 2) (activity : H → ℝ) :
    w.outputs (activity ∘ h t) = w.outputs (activity ∘ g t) := by
  funext k
  exact congrArg activity (w.early_equal hidden m drive early k)

end
end NERVA.Token.TokenReturn
