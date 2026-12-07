import Mathlib

/-!
# Compositional transitions and abstraction refinement

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Foundations.Composition

def Commutes (f : S → S) (g : T → T) (encode : S → T) : Prop := ∀ s, encode (f s) = g (encode s)
def iterate (f : S → S) : ℕ → S → S
  | 0, s => s
  | n+1, s => f (iterate f n s)
def Refines (f : S → U → S) (g : T → U → T) (encode : S → T) : Prop := ∀ s u, encode (f s u) = g (encode s) u
def productStep (f : S → S) (g : T → T) (p : S × T) : S × T := (f p.1, g p.2)
def FiberInvariant (encode : S → T) (P : S → Prop) : Prop := ∀ x y, encode x = encode y → (P x ↔ P y)

theorem identity_commutes (f : S → S) : Commutes f f id := by intro s; rfl
theorem commutes_comp (f : S → S) (g : T → T) (h : R → R) (a : S → T) (b : T → R) (ha : Commutes f g a) (hb : Commutes g h b) : Commutes f h (b ∘ a) := by intro s; simp [Function.comp_def, ha s, hb (a s)]
theorem commutes_iterate (f : S → S) (g : T → T) (e : S → T) (h : Commutes f g e) (n : ℕ) (s : S) : e (iterate f n s) = iterate g n (e s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate, h, ih]
theorem product_projection (f : S → S) (g : T → T) : Commutes (productStep f g) f Prod.fst := by intro p; rfl
theorem product_projection_right (f : S → S) (g : T → T) : Commutes (productStep f g) g Prod.snd := by intro p; rfl
theorem abstraction_collision_preserved (f : S → S) (g : T → T) (e : S → T) (h : Commutes f g e) (a b : S) (hab : e a = e b) : e (f a) = e (f b) := by rw [h a, h b, hab]
def ApproximateRefinementTarget (f : S → S) (g : T → T) (e : S → T) (d : T → T → ℝ) (ε : ℝ) : Prop := ∀ s, d (e (f s)) (g (e s)) ≤ ε

end Knowledge.Foundations.Composition
