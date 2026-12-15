module

public import Research.Generalization.PerceptualInvariance

@[expose] public section

/-! A hierarchy is strict when one level can read the coarser one but
the reverse direction loses at least one distinction. -/
namespace Research.Generalization.EmergentHierarchy

variable {X L H : Type*}

def Strict (lower : X → L) (higher : X → H) : Prop :=
  (∃ f : L → H, ∀ x, f (lower x) = higher x) ∧
    ∃ a b, higher a = higher b ∧ lower a ≠ lower b

theorem cannot_recover {lower : X → L} {higher : X → H} (h : Strict lower higher) :
    ¬ ∃ g : H → L, ∀ x, g (higher x) = lower x := by
  obtain ⟨_, a, b, same, diff⟩ := h
  rintro ⟨g, exactRead⟩
  exact diff ((exactRead a).symm.trans ((congrArg g same).trans (exactRead b)))

theorem transitive {U : Type*} {low : X → L} {mid : X → H} {high : X → U}
    (first : Strict low mid) (second : Strict mid high) : Strict low high := by
  obtain ⟨⟨f, hf⟩, a, b, same, diff⟩ := first
  obtain ⟨⟨g, hg⟩, _⟩ := second
  refine ⟨⟨g ∘ f, fun x => by simp [hf, hg]⟩, a, b, ?_, diff⟩
  rw [← hg a, ← hg b, same]

theorem two_facets : Strict (id : Bool × Bool → Bool × Bool) Prod.fst := by
  exact ⟨⟨Prod.fst, fun _ => rfl⟩, (false, true), (false, false), rfl, by decide⟩

/-- The hierarchy above does not preserve the independent second task. -/
theorem lost_facet :
    ¬ ∃ read : Bool → Bool, ∀ x : Bool × Bool, read x.1 = x.2 := by
  rw [decoder_iff Prod.fst Prod.snd]
  intro h
  exact Bool.false_ne_true (h (true,false) (true,true) rfl)

end Research.Generalization.EmergentHierarchy
