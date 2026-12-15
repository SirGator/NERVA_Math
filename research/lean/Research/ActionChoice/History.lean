module

public import Research.Integrated.Continuity

@[expose] public section

/-! LR-0086. A closed loop can constrain the world only along the
path on which it is sampled. A may include an explicit no-action case.
The worlds below are response tables indexed by tick and actual choice. -/
namespace Research.ActionChoice.History

variable {S A X : Type*}

def path (choose : S → A) (step : S → A → X → S) (world : ℕ → A → X) (s : S) : ℕ → S
  | 0 => s
  | n + 1 =>
    let z := path choose step world s n
    step z (choose z) (world n (choose z))

variable {choose : S → A} {step : S → A → X → S} {left right : ℕ → A → X} {s : S}

/-- Matching observations at the choices of just the first trajectory
suffices. Equality at alternatives that were never tried is unnecessary. -/
theorem observed_path {n : ℕ}
    (seen : ∀ i < n, let a := choose (path choose step left s i);
                      left i a = right i a) :
    path choose step left s n = path choose step right s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih fun i h => seen i (by omega)
    simp only [path, ← prev, seen n (by omega)]

theorem prior_discrepancy {n : ℕ}
    (changed : choose (path choose step left s n) ≠ choose (path choose step right s n)) :
    ∃ i < n, let a := choose (path choose step left s i);
             left i a ≠ right i a := by
  by_contra! h
  exact changed (congrArg choose (observed_path (fun i hi => not_not.mp (h i hi))))

theorem hidden_alternative :
    ∃ (left right : ℕ → Bool → Bool), left 0 true ≠ right 0 true ∧
      ∀ n, path id (fun _ _ x => x) left false n =
        path id (fun _ _ x => x) right false n := by
  refine ⟨fun _ _ => false, fun _ a => a, by decide, ?_⟩
  intro n
  apply observed_path
  intro i _
  cases i <;> rfl

/-- An immediate sensory cue can reverse a preference in the absence
of any dependence on the previous state. A common neutral cue removes it. -/
theorem transient_reversal :
    ∃ step : Bool → Bool → Bool, (∀ s, step s true = true ∧ step s false = false) ∧
      ∀ s t x, step s x = step t x :=
  ⟨fun _ x => x,fun _ => ⟨rfl,rfl⟩,fun _ _ _ => rfl⟩

/-- If the post-intervention readout only sees a restricted projection,
different choices on a common continuation require different projections. -/
theorem transfer_requires_state {Z : Type*} (extract : S → Z)
    (readout : Z → X → Z) (tail : ℕ → X) (respond : Z → A) (n : ℕ) {a b : S}
    (diff : respond (Integrated.Continuity.run readout (extract a) tail n) ≠
      respond (Integrated.Continuity.run readout (extract b) tail n)) :
    extract a ≠ extract b := by
  intro same
  exact diff (by rw [same])

end Research.ActionChoice.History
