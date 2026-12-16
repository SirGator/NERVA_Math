module

public import Mathlib

@[expose] public section

/-! LR-0087. The autonomous state includes the environment, slow traces,
queued events and random state. External interventions change the map.
The period below need not be the shortest one. -/
namespace Research.Conditioning.Recurrence

variable {S A : Type*}

def evolves (f : S → S) (z : ℕ → S) := ∀ n, z (n+1) = f (z n)
def repeats (z : ℕ → S) (start period : ℕ) :=
  0 < period ∧ ∀ t, z (start+t+period) = z (start+t)

variable {f : S → S} {z : ℕ → S} {n p : ℕ}

theorem same_future (run : evolves f z) {i j : ℕ} (same : z i = z j) (t : ℕ) :
    z (i+t) = z (j+t) := by
  induction t with
  | zero => exact same
  | succ t ih => rw [← Nat.add_assoc,← Nat.add_assoc,run,run (j+t),ih]

theorem loop_iff (run : evolves f z) (positive : 0 < p) :
    repeats z n p ↔ z (n+p) = z n := by
  refine ⟨fun h => h.2 0,fun h => ⟨positive,?_⟩⟩
  intro t
  rw [show n+t+p = n+p+t by omega]
  exact same_future run h t

theorem finite_return [Fintype S] (run : evolves f z) :
    ∃ n p, n+p ≤ Fintype.card S ∧ repeats z n p := by
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card S + 1) => z i.val) (by simp)
  have diff : a.val ≠ b.val := fun h => ne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne diff with h|h
  · refine ⟨a.val,b.val-a.val,by omega,(loop_iff run (by omega)).mpr ?_⟩
    rw [Nat.add_sub_of_le h.le]
    exact eq.symm
  · refine ⟨b.val,a.val-b.val,by omega,(loop_iff run (by omega)).mpr ?_⟩
    rw [Nat.add_sub_of_le h.le]
    exact eq

theorem visible_repeat (read : S → A) (cycle : repeats z n p) :
    repeats (read ∘ z) n p :=
  ⟨cycle.1,fun t => congrArg read (cycle.2 t)⟩

theorem visible_complete (run : evolves f z) (read : S → A) (faithful : Function.Injective read)
    (cycle : repeats (read ∘ z) n p) : repeats z n p :=
  (loop_iff run cycle.1).mpr (faithful (cycle.2 0))

/-- The state evolves even when a thresholded observation repeats
for any prescribed finite horizon. -/
theorem late_exit (k : ℕ) :
    ∃ (z : ℕ → ℕ) (read : ℕ → Bool), evolves Nat.succ z ∧
      (∀ i ≤ k, read (z i) = false) ∧ read (z (k+1)) = true := by
  refine ⟨id,fun i => decide (k < i),fun _ => rfl,?_,?_⟩
  · intro i hi
    simp [hi]
  · simp

theorem hidden_rotation :
    ∃ (z : ℕ → Bool) (read : Bool → ℕ), evolves Bool.not z ∧
      repeats (read ∘ z) 0 1 ∧ ¬ repeats z 0 1 := by
  let z : ℕ → Bool := fun i => decide (i%2 = 1)
  have run : evolves Bool.not z := by
    intro i
    apply Bool.eq_iff_iff.mpr
    simp [z]
    omega
  exact ⟨z,fun _ => 0,run,⟨by decide,fun _ => rfl⟩,
    fun h => (by decide : z 1 ≠ z 0) (h.2 0)⟩

/-- A changed initial action can be transient. Once the unmodified
transition is restored, rejoining an old state rejoins its future. -/
theorem rejoin (run : evolves f z) {other : ℕ → S} (sameRule : evolves f other)
    {i j : ℕ} (meet : other i = z j) (t : ℕ) : other (i+t) = z (j+t) := by
  induction t with
  | zero => exact meet
  | succ t ih => rw [← Nat.add_assoc,← Nat.add_assoc,sameRule,run,ih]

theorem temporary_escape :
    ∃ z other : ℕ → Bool, evolves (fun _ => false) z ∧ evolves (fun _ => false) other ∧
      other 0 ≠ z 0 ∧ ∀ n, other (n+1) = z (n+1) :=
  ⟨fun _ => false,fun i => decide (i = 0),fun _ => rfl,by simp [evolves],by decide,by simp⟩

/-- A nonnegative resource dropping by at least δ under every further
repetition can bound the run length. An exponentially tapering decrement
does not generally satisfy this hypothesis. -/
theorem repetition_cost (reserve : ℕ → ℝ) (δ : ℝ)
    (step : ∀ i < n, reserve (i+1) + δ ≤ reserve i) (funded : 0 ≤ reserve n) :
    n*δ ≤ reserve 0 := by
  have h : reserve n + n*δ ≤ reserve 0 := by
    clear funded
    induction n with
    | zero => simp
    | succ n ih =>
      have before := ih (fun i hi => step i (by omega))
      have now := step n (by omega)
      push_cast
      linarith
  linarith

end Research.Conditioning.Recurrence
