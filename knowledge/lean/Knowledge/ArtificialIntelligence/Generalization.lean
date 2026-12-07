import Mathlib

/-!
# Generalization, invariance, ambiguity and pattern completion

Sources / inspiration: CHOLLET, HOPFIELD, MATHLIB.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.ArtificialIntelligence.Generalization

def Consistent (h : X → Y) (examples : Set (X × Y)) : Prop := ∀ x y, (x,y) ∈ examples → h x = y

def ObservationalAgreement (f g : X → Y) (seen : Set X) : Prop := ∀ x ∈ seen, f x = g x

def UnseenDisagreement (f g : X → Y) (seen : Set X) : Prop := ∃ x ∉ seen, f x ≠ g x

def Generalizes (hypothesis truth : X → Y) (test : Set X) : Prop := ∀ x ∈ test, hypothesis x = truth x

def RepresentationInvariant (φ : X → Z) (transform : X → X) : Prop := ∀ x, φ (transform x) = φ x

def Equivariant (φ : X → Z) (a : X → X) (b : Z → Z) : Prop := ∀ x, φ (a x) = b (φ x)

def SufficientRepresentation (φ : X → Z) (task : X → Y) : Prop := ∃ g : Z → Y, ∀ x, g (φ x) = task x

def PatternCompletion (complete : Z → X) (corrupt : X → Z → Prop) (memories : Set X) : Prop :=
  ∀ x ∈ memories, ∀ z, corrupt x z → complete z = x

theorem conflicting_unseen_targets (predict f g : X → Y) (x : X) (h : f x ≠ g x) : ¬ (predict x = f x ∧ predict x = g x) := by
  rintro ⟨hf,hg⟩; exact h (hf.symm.trans hg)

theorem representation_collision (φ : X → Z) (task : X → Y) (a b : X) (h : φ a = φ b) (hd : task a ≠ task b) :
    ¬ SufficientRepresentation φ task := by
  rintro ⟨g,hg⟩; apply hd; rw [← hg a, ← hg b, h]

theorem invariant_readout (φ : X → Z) (g : Z → Y) (t : X → X) (h : RepresentationInvariant φ t) :
    ∀ x, g (φ (t x)) = g (φ x) := by intro x; rw [h x]

theorem equivariance_composition (φ : X → Z) (a : X → X) (b : Z → Z) (c : Z → Y) (d : Y → Y)
    (h₁ : Equivariant φ a b) (h₂ : Equivariant c b d) : Equivariant (c ∘ φ) a d := by
  intro x; simp [Function.comp_def, h₁ x, h₂ (φ x)]

theorem ambiguous_cue_impossible (complete : Z → X) (corrupt : X → Z → Prop) (mem : Set X)
    (a b : X) (z : Z) (ha : a ∈ mem) (hb : b ∈ mem) (h₁ : corrupt a z) (h₂ : corrupt b z) (hne : a ≠ b) :
    ¬ PatternCompletion complete corrupt mem := by
  intro h; exact hne ((h a ha z h₁).symm.trans (h b hb z h₂))

def FewShotTarget (train : List (X × Y) → X → Y) (tasks : Set (X → Y)) (sample : (X → Y) → List (X × Y))
    (test : Set X) (budget : ℕ) : Prop := ∀ t ∈ tasks, (sample t).length ≤ budget ∧ Generalizes (train (sample t)) t test

end Knowledge.ArtificialIntelligence.Generalization
