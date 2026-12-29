module

public import NERVA.Dynamics.PulseOrder

/-!
# Resolving pulse order despite a common temporal shift

Two distinct receptors receive one pulse each in three slots. At a fixed
observation time each coordinate depends only on the slot occupied by its
pulse. The unused slot may be anywhere. This is a question about a
projection of state and is independent of the learned output decision.
-/
@[expose] public section

namespace NERVA.Dynamics.OrderSpacing

noncomputable section

/-- Terminal responses to a single pulse in the first, second or third slot. -/
structure Responses (α : Type*) where
  early : α
  middle : α
  late : α

/-- Quiet and stimulated updates need not commute, or even be scalar. -/
def responses {S α : Type*} (q p : S → S) (out : S → α) (s : S) : Responses α :=
  ⟨out (q (q (p s))), out (q (p (q s))), out (p (q (q s)))⟩

variable {α β : Type*}

def before (x : Responses α) (y : Responses β) (u : α) (v : β) : Prop :=
  (u = x.early ∧ v = y.middle) ∨ (u = x.early ∧ v = y.late) ∨ (u = x.middle ∧ v = y.late)

/-- An arbitrary function of the two coordinates alone must give a
consistent order for all three possible locations of the gap. -/
def Resolves (x : Responses α) (y : Responses β) : Prop :=
  ∃ d : α → β → Prop, ∀ u v, (before x y u v → d u v) ∧ (before y x v u → ¬ d u v)

/-- Exact collision test. The extremes must differ in each coordinate,
and neither adjacent step may be invisible to both receptors. -/
theorem resolves_iff (x : Responses α) (y : Responses β) :
    Resolves x y ↔
      x.early ≠ x.late ∧ y.early ≠ y.late ∧
      (x.early ≠ x.middle ∨ y.early ≠ y.middle) ∧
      (x.middle ≠ x.late ∨ y.middle ≠ y.late) := by
  constructor
  · rintro ⟨d,h⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro hx
      exact (h x.early y.middle).2 (.inr (.inr ⟨rfl,hx⟩))
        ((h x.early y.middle).1 (.inl ⟨rfl,rfl⟩))
    · intro hy
      exact (h x.middle y.late).2 (.inl ⟨hy.symm,rfl⟩)
        ((h x.middle y.late).1 (.inr (.inr ⟨rfl,rfl⟩)))
    · by_contra! hbad
      exact (h x.early y.middle).2 (.inl ⟨hbad.2.symm,hbad.1⟩)
        ((h x.early y.middle).1 (.inl ⟨rfl,rfl⟩))
    · by_contra! hbad
      exact (h x.middle y.late).2 (.inr (.inr ⟨hbad.2.symm,hbad.1⟩))
        ((h x.middle y.late).1 (.inr (.inr ⟨rfl,rfl⟩)))
  · rintro ⟨hx,hy,h₁,h₂⟩
    refine ⟨before x y, ?_⟩
    intro u v
    refine ⟨id, ?_⟩
    unfold before
    grind

variable (x y : Responses ℝ)

/-- Uniform lower bound on the largest coordinate change for opposite orders. -/
def Apart (δ : ℝ) : Prop :=
  ∀ a b c d, before x y a b → before y x d c →
    δ ≤ max |a-c| |b-d|

/-- All nine cross-order comparisons reduce to four sharp bounds. -/
theorem apart_iff (δ : ℝ) :
    Apart x y δ ↔
      δ ≤ |x.early-x.late| ∧ δ ≤ |y.late-y.early| ∧
      δ ≤ max |x.early-x.middle| |y.middle-y.early| ∧
      δ ≤ max |x.middle-x.late| |y.late-y.middle| := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · simpa using h _ _ _ _ (.inl ⟨rfl,rfl⟩) (.inr (.inr ⟨rfl,rfl⟩))
    · simpa using h _ _ _ _ (.inr (.inr ⟨rfl,rfl⟩)) (.inl ⟨rfl,rfl⟩)
    · exact h _ _ _ _ (.inl ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩)
    · exact h _ _ _ _ (.inr (.inr ⟨rfl,rfl⟩)) (.inr (.inr ⟨rfl,rfl⟩))
  · rintro ⟨hx,hy,h₁,h₂⟩ a b c d h k
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals first | exact h₁ | exact h₂ | exact hx.trans (le_max_left ..) | exact hy.trans (le_max_right ..)

/-- If both coordinates are measured within ε, no two opposite orders
can give the same noisy observation when their gap exceeds 2 ε. -/
theorem robust {δ ε : ℝ} (sep : Apart x y δ) (margin : 2*ε < δ)
    {a b c d u v : ℝ} (h : before x y a b) (k : before y x d c)
    (ua : |u-a| ≤ ε) (vb : |v-b| ≤ ε) (uc : |u-c| ≤ ε) (vd : |v-d| ≤ ε) : False := by
  apply not_lt_of_ge (sep a b c d h k) -- reduce to the two coordinate inequalities
  apply lt_of_le_of_lt _ margin
  apply max_le
  · rw [abs_le]
    constructor <;> linarith [(abs_le.mp ua).1,(abs_le.mp ua).2,(abs_le.mp uc).1,(abs_le.mp uc).2]
  · rw [abs_le]
    constructor <;> linarith [(abs_le.mp vb).1,(abs_le.mp vb).2,(abs_le.mp vd).1,(abs_le.mp vd).2]

end
end NERVA.Dynamics.OrderSpacing
