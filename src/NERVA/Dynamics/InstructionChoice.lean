module

public import NERVA.Dynamics.BindingInteraction

/-!
# Verbs, ordinal words and the order of the candidate answers

For two distinct letters use the logit of A minus the logit of B.
The three switches are give/omit, first/second, AB/BA. Toggling any
one of them reverses the intended sign. The result concerns a fixed
prefix and a binary comparison. Other tokens can still outrank both.
-/

@[expose] public section
namespace NERVA.Dynamics.InstructionChoice
noncomputable section

open NERVA.Dynamics.ContextBinding

abbrev Table := Bool → Bool → Bool → ℝ

/-- The order-independent identity of the desired output. -/
def sign (verb rank order : Bool) : ℝ :=
  if (verb != rank) != order then -1 else 1

/-- The verb by rank interaction at fixed candidate order. -/
def square (x : Table) (k : Bool) : ℝ :=
  interaction (x false false k) (x false true k) (x true false k) (x true true k)

/-- Mean margin in the intended direction across the eight requests. -/
def effect (x : Table) : ℝ := (square x false - square x true) / 8

/-- Allows arbitrary terms of one or two inputs, including a free offset. -/
def Pairwise (x : Table) : Prop :=
  ∃ a b c : Bool → Bool → ℝ, ∀ i j k, x i j k = a i j + b i k + c j k

def Margin (x : Table) (m : ℝ) : Prop :=
  ∀ i j k, m ≤ sign i j k * x i j k

theorem pairwise_iff (x : Table) : Pairwise x ↔ effect x = 0 := by
  constructor
  · rintro ⟨a,b,c,h⟩
    simp only [effect,square,interaction,h]
    ring
  · intro h
    unfold effect square interaction at h
    refine ⟨fun i j => x i j false,
            fun i k => x i false k - x i false false,
            fun j k => x false j k - x false j false - x false false k + x false false false, ?_⟩
    intro i j k
    cases i <;> cases j <;> cases k <;> linarith

theorem required {x : Table} {m : ℝ} (h : Margin x m) : m ≤ effect x := by
  have a := h false false false
  have b := h false true false
  have c := h true false false
  have d := h true true false
  have e := h false false true
  have f := h false true true
  have g := h true false true
  have i := h true true true
  simp [sign] at a b c d e f g i
  unfold effect square interaction
  linarith

theorem no_pairwise {x : Table} {m : ℝ} (hm : 0 < m) (h : Margin x m) :
    ¬ Pairwise x := by
  intro hp
  exact (not_le_of_gt hm) ((pairwise_iff x).mp hp ▸ required h)

/-- The energy in an individual cell is not needed for this estimate.
Only the eight differences of output activity matter. -/
theorem error_bound (x y : Table) {ε : ℝ}
    (h : ∀ i j k, |x i j k - y i j k| ≤ ε) :
    |effect x - effect y| ≤ ε := by
  have a := abs_le.mp (h false false false)
  have b := abs_le.mp (h false true false)
  have c := abs_le.mp (h true false false)
  have d := abs_le.mp (h true true false)
  have e := abs_le.mp (h false false true)
  have f := abs_le.mp (h false true true)
  have g := abs_le.mp (h true false true)
  have i := abs_le.mp (h true true true)
  unfold effect square interaction
  rw [abs_le]
  constructor <;> linarith

/-- Remove only the component whose sign depends on all three factors. -/
def project (x : Table) : Table := fun i j k => x i j k - sign i j k * effect x

theorem project_pairwise (x : Table) : Pairwise (project x) := by
  rw [pairwise_iff]
  simp [effect,square,interaction,project,sign]
  ring

/-- Exact distance in the uniform norm to the space of pairwise scores. -/
theorem distance (x : Table) (ε : ℝ) :
    (∃ y, Pairwise y ∧ ∀ i j k, |x i j k - y i j k| ≤ ε) ↔ |effect x| ≤ ε := by
  constructor
  · rintro ⟨y,hp,h⟩
    simpa [(pairwise_iff y).mp hp] using error_bound x y h
  · intro h
    refine ⟨project x, project_pairwise x, ?_⟩
    intro i j k
    cases i <;> cases j <;> cases k <;> simpa [project,sign] using h

/-- The common margin additionally depends on the worst aligned residual.
This separates signal strength from consistency across all eight requests. -/
theorem margin_iff (x : Table) (m : ℝ) :
    Margin x m ↔ ∀ i j k, m - sign i j k * project x i j k ≤ effect x := by
  have row : ∀ i j k, sign i j k * project x i j k =
      sign i j k * x i j k - effect x := by
    intro i j k
    unfold project sign
    split <;> ring
  simp only [Margin,row]
  constructor <;> intro h i j k <;> linarith [h i j k]

end
end NERVA.Dynamics.InstructionChoice
