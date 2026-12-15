module

public import Mathlib
public import Research.Scaling.Activity

@[expose] public section

/-! LR-0074 · NSCRD. A recording made of replicas has exactly the original range. -/
namespace Research.Scaling.Redundancy

open Activity
variable {X Y : Type*} [Fintype X] [DecidableEq Y]

theorem copies (f : X → Y) {m : ℕ} (hm : 0 < m) :
    (codes (fun x (_ : Fin m) => f x)).card = (codes f).card := by
  classical
  let copy (y : Y) (_ : Fin m) := y
  have inj : Function.Injective copy := fun _ _ h => congrFun h ⟨0,hm⟩
  change (Finset.univ.image (copy ∘ f)).card = _
  rw [← Finset.image_image, Finset.card_image_of_injective _ inj]
  rfl

theorem synchronized {n : ℕ} (f : X → Bool) :
    (codes (fun x (_ : Fin n) => f x)).card ≤ 2 := by
  let cp := fun (b : Bool) (_ : Fin n) => b
  have h := Finset.card_image_le (s:=codes f) (f:=cp)
  have k : (codes f).card ≤ 2 := by simpa using Finset.card_le_univ (codes f)
  unfold codes at *
  rw [Finset.image_image] at h
  exact h.trans k

end Research.Scaling.Redundancy
