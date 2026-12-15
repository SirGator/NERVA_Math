module

public import Research.Temporal.Plasticity

@[expose] public section

/-! LR-0085. A step advances a complete state including in-flight events,
random state, local traces and environment. Empty input still takes a step. -/
namespace Research.Integrated.Continuity

variable {S X : Type*}

def run (f : S → X → S) (s : S) (u : ℕ → X) : ℕ → S
  | 0 => s
  | n + 1 => f (run f s u n) (u n)

theorem resume (f : S → X → S) (s : S) (u : ℕ → X) (n m : ℕ) :
    run f s u (n+m) = run f (run f s u n) (fun i => u (n+i)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc]
    simp only [run, ih]

theorem same_history (f : S → X → S) (s : S) (u v : ℕ → X) (n : ℕ)
    (h : ∀ i < n, u i = v i) : run f s u n = run f s v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, ih (fun i hi => h i (by omega)), h n (by omega)]

def viable (active : ℕ → Prop) (n : ℕ) := ∀ t < n, active t

theorem cover (active : ℕ → Prop) (n m : ℕ) :
    viable active (n+m) ↔ viable active n ∧ viable (fun i => active (n+i)) m := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), fun i hi => h (n+i) (by omega)⟩
  · rintro ⟨a,b⟩ i hi
    by_cases h : i < n
    · exact a i h
    · have eq : n+(i-n) = i := by omega
      exact eq ▸ (show active (n+(i-n)) from b (i-n) (by omega))

theorem any_finite_run (n : ℕ) : ∃ active, viable active n ∧ ¬ viable active (n+1) :=
  ⟨fun t => t < n, fun _ h => h, fun h => (Nat.lt_irrefl n) (h n (by omega))⟩

/-- All quantities use the same clock. A wall-clock suspension need not
advance the simulated pause. Both eligibility endpoints are excluded. -/
theorem pause_band (issued copyDelay pause latency width : ℕ) :
    Temporal.Plasticity.earlyPair (issued+copyDelay) (issued+pause+latency) width ↔
      copyDelay < pause+latency ∧ pause+latency < copyDelay+width := by
  unfold Temporal.Plasticity.earlyPair
  omega

theorem pause_can_destroy :
    Temporal.Plasticity.earlyPair 3 5 4 ∧ ¬ Temporal.Plasticity.earlyPair 3 (5+2) 4 := by
  unfold Temporal.Plasticity.earlyPair
  decide

/-- An action and an external cue coincide observationally. Fixing the cue
while suppressing the action separates two possible mechanisms. -/
theorem cue_confound :
    ∃ action cue : Bool → Bool → Bool, (∀ a, action a a = cue a a) ∧
      action false true ≠ cue false true :=
  ⟨fun a _ => a,fun _ e => e,fun _ => rfl,by decide⟩

end Research.Integrated.Continuity
