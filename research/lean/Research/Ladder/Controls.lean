module

public import Research.Ladder.Retention

@[expose] public section

/-! LR-0080. Elements of these sets are matched sessions, never
individual spikes. Comparisons are identities, not significance tests. -/
namespace Research.Ladder.Controls

open Exclusivity Retention

theorem paired_gain (treated control : Finset ℕ) :
    control.card < treated.card ↔ (control \ treated).card < (treated \ control).card := by
  have := Temporal.Acquisition.paired_excess treated control
  omega

theorem common_wins (treated repeatArm frozen : Finset ℕ) :
    treated.card - (repeatArm.card + frozen.card) ≤
      (treated \ (repeatArm ∪ frozen)).card := by
  have h := Finset.card_union_le repeatArm frozen
  have b := Finset.le_card_sdiff (repeatArm ∪ frozen) treated
  omega

theorem separate_advantages :
    ∃ t a b : Finset ℕ, a.card < t.card ∧ b.card < t.card ∧ t \ (a ∪ b) = ∅ :=
  ⟨{0,1},{0},{1},by decide⟩

/-- Equal success counts for each of the four requirements may hide
a complete absence of joint success, even at 75 percent individually. -/
theorem marginal_trap :
    ∃ success : ℕ → Finset ℕ, (∀ i ∈ Finset.range 4, (success i).card = 3) ∧
      ¬ ∃ s, ∀ i ∈ Finset.range 4, s ∈ success i := by
  refine ⟨fun i => (Finset.range 4).erase i,?_,?_⟩
  · intro i hi
    rw [Finset.card_erase_of_mem hi]
    rfl
  · rintro ⟨s,h⟩
    have inside := (Finset.mem_erase.mp (h 0 (by decide))).2
    exact (Finset.mem_erase.mp (h s inside)).1 rfl

theorem displaced_carrier :
    ∃ (old new : Responses), (∀ i ∈ Finset.range 4, (old i).card = (new i).card) ∧
      passes (Finset.range 4) old ∧ passes (Finset.range 4) new ∧
      ¬ passes (Finset.range 4) (fun i => old i ∩ new i) := by
  refine ⟨fun i => {i},fun i => {i+4},by simp,?_,?_,?_⟩
  · simp [passes]
  · simp [passes]
  · intro h
    exact (show ¬ ({0} ∩ ({4} : Features)).Nonempty by decide) (h.2 0 (by decide))

theorem exposure_witness {State Stimulus Outcome : Type*}
    (update : State → Stimulus → State) (readout : State → Outcome) (s : State)
    (planned replacement : List Stimulus)
    (difference : readout (planned.foldl update s) ≠ readout (replacement.foldl update s)) :
    planned ≠ replacement ∧ planned.foldl update s ≠ replacement.foldl update s := by
  exact ⟨fun h => difference (by rw [h]),fun h => difference (congrArg readout h)⟩

/-- An outcome can change with a fixed memory register through a
transient alone. A later washout can erase that entire difference. -/
theorem transient_only :
    ∃ update : (ℕ × Bool) → Bool → (ℕ × Bool),
      (∀ s x, (update s x).1 = s.1) ∧
      (update (0,false) true).2 ≠ (update (0,false) false).2 ∧
      update (update (0,false) true) false = update (update (0,false) false) false :=
  ⟨fun s x => (s.1,x),fun _ _ => rfl,by decide, rfl⟩

theorem stricter_history {prior previous final : Features} (older : prior ⊆ previous) :
    Temporal.Acquisition.acquired previous final ⊆ Temporal.Acquisition.acquired prior final :=
  fun _ h => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1,
    fun old => (Finset.mem_sdiff.mp h).2 (older old)⟩

end Research.Ladder.Controls
