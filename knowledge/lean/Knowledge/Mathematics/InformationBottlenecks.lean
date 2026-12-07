import Mathlib

/-!
# Finite codes, sufficient statistics and task-dependent compression

Sources / inspiration: SHANNON, BOTTLENECK, MATHLIB.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Mathematics.InformationBottlenecks

def SufficientFor (encode : X → Z) (task : X → Y) : Prop := ∀ x y, encode x = encode y → task x = task y
def Decodes (encode : X → Z) (decode : Z → Y) (task : X → Y) : Prop := ∀ x, decode (encode x) = task x
def Coarser (a : X → A) (b : X → B) : Prop := ∀ x y, a x = a y → b x = b y
def JointCode (a : X → A) (b : X → B) (x : X) : A × B := (a x,b x)
def TaskFamilySufficiency (e : X → Z) (tasks : Set (X → Y)) : Prop := ∀ t ∈ tasks, SufficientFor e t

theorem decoder_sufficient (e : X → Z) (d : Z → Y) (t : X → Y) (h : Decodes e d t) : SufficientFor e t := by intro x y he; rw [← h x, ← h y, he]
theorem sufficiency_refinement (a : X → A) (b : X → B) (t : X → Y) (hab : Coarser a b) (h : SufficientFor b t) : SufficientFor a t := by intro x y he; exact h x y (hab x y he)
theorem joint_code_left (a : X → A) (b : X → B) : Coarser (JointCode a b) a := by intro x y h; exact congrArg Prod.fst h
theorem joint_code_right (a : X → A) (b : X → B) : Coarser (JointCode a b) b := by intro x y h; exact congrArg Prod.snd h
theorem identity_sufficient (t : X → Y) : SufficientFor id t := by intro x y h; exact congrArg t h
theorem family_subset (e : X → Z) (a b : Set (X → Y)) (h : a ⊆ b) (hb : TaskFamilySufficiency e b) : TaskFamilySufficiency e a := by intro t ht; exact hb t (h ht)
def MinimalSufficientCodeTarget [Fintype Z] (e : X → Z) (t : X → Y) : Prop := SufficientFor e t ∧ ∀ (k : ℕ) (g : X → Fin k), SufficientFor g t → Fintype.card Z ≤ k

end Knowledge.Mathematics.InformationBottlenecks
