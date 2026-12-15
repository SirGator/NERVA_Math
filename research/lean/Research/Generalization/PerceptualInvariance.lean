module

public import Mathlib

@[expose] public section

/-! A decoder exists on all tested views exactly when observational
fibres do not mix required outputs. This says nothing about acquisition. -/
namespace Research.Generalization

variable {X Y Z : Type*}

theorem decoder_iff [Nonempty Z] (observe : X → Y) (target : X → Z) :
    (∃ read : Y → Z, ∀ x, read (observe x) = target x) ↔
      ∀ a b, observe a = observe b → target a = target b := by
  classical
  constructor
  · rintro ⟨read, exactRead⟩ a b h
    rw [← exactRead a, ← exactRead b, h]
  · intro h
    refine ⟨fun y => if hy : ∃ x, observe x = y then
      target (Classical.choose hy) else Classical.arbitrary Z, ?_⟩
    intro x
    have hx : ∃ a, observe a = observe x := ⟨x, rfl⟩
    simp only [dite_eq_left hx]
    exact h _ _ (Classical.choose_spec hx)

theorem all_views_iff {Object View : Type*} [Nonempty Object]
    (render : Object → View → X) (encode : X → Y) :
    (∃ read : Y → Object, ∀ p : Object × View, read (encode (render p.1 p.2)) = p.1) ↔
      ∀ a b i j, encode (render a i) = encode (render b j) → a = b := by
  rw [decoder_iff (fun p : Object × View => encode (render p.1 p.2)) Prod.fst]
  exact ⟨fun h a b i j => h (a, i) (b, j), fun h a b => h a.1 b.1 a.2 b.2⟩

/-- Coordinate of a neighbour relative to a center. Both must still be visible. -/
theorem offset_translation (x y dx dy : ℤ × ℤ) (same : dx = dy) :
    (y + dy) - (x + dx) = y - x := by
  rw [same, add_sub_add_right_eq_sub]

theorem invariant_collapse :
    ¬ ∃ read : Unit → Bool, ∀ x : Bool, read () = x := by
  rintro ⟨_, h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

/-- If a feature is absent from every exposure, the training traces do
not determine its value even for a deterministic binary readout. -/
theorem missing_view {known : Set X} {fresh : X} (absent : fresh ∉ known) :
    ∃ f g : X → Bool, Set.EqOn f g known ∧ f fresh ≠ g fresh := by
  classical
  refine ⟨fun _ => false, fun x => decide (x = fresh), ?_, by simp⟩
  intro x hx
  have ne : x ≠ fresh := fun eq => absent (eq ▸ hx)
  simp [ne]

end Research.Generalization
