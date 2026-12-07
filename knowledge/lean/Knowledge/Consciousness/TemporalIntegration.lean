import Mathlib

/-!
# Temporal context and state history distinguishability

Sources / inspiration: RPT, GNWT, AI-CONSCIOUSNESS.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Consciousness.TemporalIntegration

def Instantaneous (r : List X → Y) : Prop := ∃ f : Option X → Y, ∀ h, r h = f h.getLast?
def ContextDependence (r : List X → Y) : Prop := ∃ a b, a.getLast? = b.getLast? ∧ r a ≠ r b
def windowed (n : ℕ) (xs : List X) : List X := xs.drop (xs.length-n)
def WindowLimited (r : List X → Y) (n : ℕ) : Prop := ∀ a b, windowed n a = windowed n b → r a = r b

theorem instantaneous_excludes_context (r : List X → Y) (h : Instantaneous r) : ¬ ContextDependence r := by
  obtain ⟨f,hf⟩ := h; rintro ⟨a,b,he,hn⟩; apply hn; rw [hf a,hf b,he]
theorem zero_window_constant (r : List X → Y) (h : WindowLimited r 0) (a b : List X) : r a = r b := by apply h; simp [windowed]
theorem prefix_memory_example : ContextDependence (fun xs : List Bool => xs.length) := by refine ⟨[true],[false,true],?_,?_⟩ <;> decide
def TemporalBindingTarget (r : List X → Y) (a b : List X) : Prop := a.getLast? = b.getLast? ∧ r a ≠ r b

end Knowledge.Consciousness.TemporalIntegration
