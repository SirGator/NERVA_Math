import Mathlib

/-!
# Operational differentiation and joint dependence

Sources / inspiration: MATHLIB, IIT, PCI.
Draft v0.4. Original simplified formalization; not compiled.
Open propositions express research targets, not established facts.
-/

namespace Knowledge.Consciousness.DifferentiationIntegration

variable {A B Y : Type*}
def DependsLeft (f : A → B → Y) : Prop := ∃ a a' b, f a b ≠ f a' b
def DependsRight (f : A → B → Y) : Prop := ∃ a b b', f a b ≠ f a b'
def JointDependence (f : A → B → Y) : Prop := DependsLeft f ∧ DependsRight f
theorem left_only_no_joint (g : A → Y) : ¬ JointDependence (fun a (_ : B) => g a) := by rintro ⟨_,a,b,b',h⟩; exact h rfl
theorem right_only_no_joint (g : B → Y) : ¬ JointDependence (fun (_ : A) b => g b) := by rintro ⟨⟨a,a',b,h⟩,_⟩; exact h rfl
theorem xor_joint : JointDependence (fun a b : Bool => xor a b) := by constructor; · exact ⟨false,true,false,by decide⟩; · exact ⟨false,false,true,by decide⟩
def IntegrationBeyondDependenceTarget (f : A → B → Y) : Prop := JointDependence f
/- This proxy neither defines IIT nor establishes phenomenal experience. -/

end Knowledge.Consciousness.DifferentiationIntegration
