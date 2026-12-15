module

public import Research.Regulation.PatternSeparation
public import Research.Scaling.Projection

@[expose] public section

/-! LR-0079. A filter may lose information before any downstream
interaction. State must include all history, delays and randomness. -/
namespace Research.Regulation.RelayFiltering

open AESM.GrowthEfficiency PatternSeparation

def mapped (f : ℕ → ℕ) (p : Probe) : Probe := ⟨p.a.image f,p.b.image f⟩

theorem relabeling (p : Probe) (f : ℕ → ℕ) (inj : Function.Injective f) :
    effective (mapped f p) = effective p := by
  have i : common (mapped f p) = common p := by
    simp only [common,mapped,← Finset.image_inter p.a p.b inj]
    exact Finset.card_image_of_injective _ inj
  have u : unionSize (mapped f p) = unionSize p := by
    unfold unionSize active mapped
    dsimp only
    rw [← Finset.image_union,Finset.card_image_of_injective _ inj]
  have b : bilateral (mapped f p) ↔ bilateral p := by simp [bilateral,mapped]
  simp only [effective,separation,overlap,u,i,b]

theorem merged_sources :
    ∃ p : Probe, effective p = 1 ∧ effective (mapped (fun _ => 0) p) = 0 := by
  refine ⟨⟨{1},{2}⟩,(perfect _).mpr (by decide),?_⟩
  rw [ratio (by decide),show exclusiveCount (mapped (fun _ => 0) ⟨{1},{2}⟩) = 0 by decide]
  simp

/-- Summing over the two presentation times loses the order, even
when the two instantaneous stimuli have disjoint support. -/
theorem order_loss (f : Finset ℕ → Finset ℕ) (x y : Finset ℕ) :
    effective ⟨f (x ∪ y),f (y ∪ x)⟩ = 0 := by
  rw [Finset.union_comm y x]
  by_cases b : bilateral ⟨f (x ∪ y),f (x ∪ y)⟩
  · rw [ratio b]; simp [exclusiveCount,selectA,selectB]
  · simp [effective,b]

/-- Matched recurrent processing preserves an initial collision. Each
next update can use the entire state, including feedback. -/
theorem feedback_collision {X Y S : Type*} (p : X → Y) (step : ℕ → S → Y → S)
    (x y : ℕ → X) (s t : ℕ → S) (n : ℕ) (same : s 0 = t 0)
    (lost : ∀ i < n, p (x i) = p (y i))
    (left : ∀ i < n, s (i+1) = step i (s i) (p (x i)))
    (right : ∀ i < n, t (i+1) = step i (t i) (p (y i))) :
    s n = t n := by
  induction n with
  | zero => exact same
  | succ n ih =>
    rw [left n (by omega),right n (by omega)]
    exact Scaling.Projection.collision p (step n)
      (ih (fun i h => lost i (by omega)) (fun i h => left i (by omega))
        (fun i h => right i (by omega))) (lost n (by omega))

theorem context_confound :
    ∃ f : Bool → ℕ → Finset ℕ, (∀ state x y, f state x = f state y) ∧
      effective ⟨f true 0,f false 0⟩ = 1 :=
  ⟨fun state _ => if state then {1} else {2},fun _ _ _ => rfl,(perfect _).mpr (by decide)⟩

end Research.Regulation.RelayFiltering
