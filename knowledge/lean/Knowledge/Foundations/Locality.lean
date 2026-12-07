import Mathlib

/-!
# Local information and causal dependence

Sources / inspiration: NERVA-COUPLING, MATHLIB.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.Foundations.Locality

structure LocalRule (S L A : Type*) where
  observe : S → L
  update : L → A

def Induced (r : LocalRule S L A) (s : S) : A := r.update (r.observe s)

def FactorsThrough (observe : S → L) (desired : S → A) : Prop := ∃ f : L → A, ∀ s, f (observe s) = desired s

def FiberConstant (observe : S → L) (desired : S → A) : Prop :=
  ∀ a b, observe a = observe b → desired a = desired b

def ChannelIndependent (step : (I → V) → U → (I → V)) : Prop :=
  ∀ a b u i, a i = b i → step a u i = step b u i

def LocalOn (neighbors : I → Set I) (step : (I → V) → U → (I → V)) : Prop :=
  ∀ a b u i, (∀ j ∈ neighbors i, a j = b j) → step a u i = step b u i

theorem local_observation_collision (r : LocalRule S L A) (a b : S)
    (h : r.observe a = r.observe b) : Induced r a = Induced r b := by simp [Induced, h]

theorem factor_implies_fiber (o : S → L) (d : S → A) (h : FactorsThrough o d) : FiberConstant o d := by
  obtain ⟨f, hf⟩ := h
  intro a b hab
  rw [← hf a, ← hf b, hab]

theorem impossible_local_target (o : S → L) (d : S → A) (a b : S)
    (ho : o a = o b) (hd : d a ≠ d b) : ¬ FactorsThrough o d := by
  intro h; exact hd (factor_implies_fiber o d h a b ho)

theorem independence_is_singleton_locality (f : (I → V) → U → (I → V)) :
    ChannelIndependent f ↔ LocalOn (fun i => {i}) f := by
  constructor
  · intro h a b u i hab; exact h a b u i (hab i (by simp))
  · intro h a b u i hab
    apply h a b u i
    intro j hj
    have he : j = i := by simpa using hj
    subst j
    exact hab

def HasExternalFeedback (step : S → U → R → S) : Prop := ∃ s u r₁ r₂, step s u r₁ ≠ step s u r₂

def FeedbackFree (step : S → U → R → S) : Prop := ∀ s u r₁ r₂, step s u r₁ = step s u r₂

theorem feedback_free_not_external (f : S → U → R → S) (h : FeedbackFree f) : ¬ HasExternalFeedback f := by
  rintro ⟨s,u,r₁,r₂,hn⟩; exact hn (h s u r₁ r₂)

def CausalInfluence (step : (I → V) → U → (I → V)) (source target : I) : Prop :=
  ∃ a b u, (∀ j, j ≠ source → a j = b j) ∧ step a u target ≠ step b u target

theorem nonneighbor_no_one_step_influence (n : I → Set I) (f : (I → V) → U → (I → V))
    (h : LocalOn n f) (i j : I) (hn : i ∉ n j) : ¬ CausalInfluence f i j := by
  rintro ⟨a,b,u,hab,hne⟩
  apply hne; apply h a b u j
  intro k hk; apply hab k; intro he; subst k; exact hn hk

end Knowledge.Foundations.Locality
