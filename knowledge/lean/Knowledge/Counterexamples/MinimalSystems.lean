import Mathlib
import Knowledge.Foundations.Locality
import Knowledge.Mathematics.Dynamics
import Knowledge.ArtificialIntelligence.Generalization
import Knowledge.Emergence.LocalToGlobal

/-!
# Concrete counterexamples to overstrong claims

Sources / inspiration: NERVA-COUPLING, INFOMORPHIC, MATHLIB.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.Counterexamples.MinimalSystems

open Knowledge.Foundations.Locality
open Knowledge.Mathematics.Dynamics
open Knowledge.ArtificialIntelligence.Generalization
open Knowledge.Emergence.LocalToGlobal

def coupled (x : Bool → ℕ) (_ : Unit) (_ : Bool) : ℕ := x false + x true

def firstState (i : Bool) : ℕ := if i then 1 else 0

def zeroState (_ : Bool) : ℕ := 0

theorem coupled_is_local_on_full_neighborhood : LocalOn (fun _ : Bool => Set.univ) coupled := by
  intro a b u i h; unfold coupled; rw [h false (by simp), h true (by simp)]

theorem coupled_not_channel_independent : ¬ ChannelIndependent coupled := by
  intro h
  have hh := h firstState zeroState () false (by decide)
  norm_num [coupled,firstState,zeroState] at hh

theorem local_does_not_imply_independent : ∃ f : (Bool → ℕ) → Unit → Bool → ℕ,
    LocalOn (fun _ : Bool => Set.univ) f ∧ ¬ ChannelIndependent f :=
  ⟨coupled,coupled_is_local_on_full_neighborhood,coupled_not_channel_independent⟩

def erased (_ : Bool) : Bool := false

theorem erased_collapses_distinction : erased true = erased false := rfl

theorem erased_not_injective : ¬ Function.Injective erased := by
  intro h; have hh := h (show erased true = erased false from rfl); contradiction

def targetA (_ : Bool) : Bool := false

def targetB (x : Bool) : Bool := x

theorem same_training_different_test : ObservationalAgreement targetA targetB {false} ∧ UnseenDisagreement targetA targetB {false} := by
  constructor
  · intro x hx; have he : x = false := by simpa using hx; subst x; rfl
  · refine ⟨true,by simp,?_⟩; decide

def symmetricZero (_ : Bool) : ℕ := 0

def swap (x : Bool → ℕ) (i : Bool) : ℕ := x (!i)

def increment (x : Bool → ℕ) (i : Bool) : ℕ := x i + 1

theorem symmetric_increment : SymmetricUpdate increment swap := by intro x; rfl

theorem symmetric_initial : SymmetricState swap symmetricZero := by rfl

theorem symmetric_network_cannot_break_symmetry : ∀ n, SymmetricState swap (iterate increment n symmetricZero) :=
  symmetry_preserved_iterated increment swap symmetric_increment symmetricZero

def xor (a b : Bool) : Bool := a != b

theorem xor_single_input_ambiguous : xor false false ≠ xor false true := by decide

theorem xor_requires_more_than_left_input : ¬ ∃ f : Bool → Bool, ∀ a b, f a = xor a b := by
  rintro ⟨f,h⟩; have ha := h false false; have hb := h false true
  exact xor_single_input_ambiguous (ha.symm.trans hb)

end Knowledge.Counterexamples.MinimalSystems
