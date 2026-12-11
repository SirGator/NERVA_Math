import Research.Model.Discovery

/-! Independent representational limits in the quantity experiment. -/
namespace Research.DiscoveryScaling

theorem clipped_output {target bound : Nat} (large : bound < target) (v : Nat) :
    min v bound ≠ target :=
  ne_of_lt (lt_of_le_of_lt (min_le_right v bound) large)

theorem indistinguishable {X Y S : Type} (sensor : X → S) (decode : S → Y)
    (target : X → Y) (a b : X) (aliasing : sensor a = sensor b)
    (different : target a ≠ target b) :
    decode (sensor a) ≠ target a ∨ decode (sensor b) ≠ target b := by
  by_cases h : decode (sensor a) = target a
  · right
    intro hb
    exact different (h.symm.trans ((congrArg decode aliasing).trans hb))
  exact Or.inl h

def representable (cap : Nat) : Nat :=
  ((List.range 16).flatMap fun x =>
    (List.range 16).filter fun y => (x ≥ 4 ∨ y ≥ 4) ∧ x * y ≤ cap).length

set_option maxRecDepth 8192 in
example : representable 15 = 60 ∧ representable 63 = 148 ∧ representable 255 = 240 := by
  decide

end Research.DiscoveryScaling
