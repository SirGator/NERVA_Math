module

public import Research.Ladder.Controls

@[expose] public section

/-! LR-0080. A deterministic two-stage abstraction of a diagnostic probe.
For a real claim of mediation the predicted intermediate must be the
actual input to the second map; a direct bypass is outside this model. -/
namespace Research.Ladder.Composition

variable {X Y Z : Type*}

theorem correct_chain (f u : X → Y) (g v : Y → Z) (x : X) :
    u x = f x ∧ v (u x) = g (f x) ↔ u x = f x ∧ v (f x) = g (f x) := by
  constructor <;> rintro ⟨h,k⟩ <;> exact ⟨h,by simpa only [h] using k⟩

theorem faithful_second {f u : X → Y} {g v : Y → Z} {x : X}
    (injective : Function.Injective g) (faithful : v (u x) = g (u x))
    (endpoint : v (u x) = g (f x)) : u x = f x :=
  injective (faithful.symm.trans endpoint)

/-- A relabeling of every intermediate and the inverse relabeling on
the second leg yield exactly the same outputs on all inputs. -/
theorem relabeling (f : X → Y) (g : Y → Z) (p : Y ≃ Y) :
    (g ∘ p.symm) ∘ (p ∘ f) = g ∘ f := by
  funext x
  simp

theorem double_error :
    ∃ u v : Bool → Bool, (∀ x, u x ≠ x) ∧ (∀ y, v y ≠ y) ∧
      (∀ x, v (u x) = x) :=
  ⟨Bool.not,Bool.not,by decide,by decide,by decide⟩

end Research.Ladder.Composition
