module

public import Research.LocalDynamics.Association

@[expose] public section

/-! LR-0084. A single contact's exposure trace is updated from
presented drive in [0,1]. Its complement is an intrinsic response
factor, not a measure of semantics, progress or utility. -/
namespace Research.LocalDynamics.Habituation
open Association

noncomputable section

def novelty (familiar : ℝ) := 1-familiar
def drive (input familiar : ℝ) := input*novelty familiar

theorem envelope {x h : ℝ} (signal : x ∈ Set.Icc (0:ℝ) 1) (habit : h ∈ Set.Icc (0:ℝ) 1) :
    drive x h ∈ Set.Icc (0:ℝ) x :=
  ⟨mul_nonneg signal.1 (sub_nonneg.mpr habit.2),
    mul_le_of_le_one_right signal.1 (by unfold novelty; linarith [habit.1])⟩

theorem repeated (p : ℝ) (n : ℕ) : drive 1 (trace p 0 1 n) = p^n := by
  rw [drive,novelty,acquisition]
  ring

theorem attenuated {p : ℝ} (legal : p ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    drive 1 (trace p 0 1 (n+1)) < drive 1 (trace p 0 1 n) := by
  rw [repeated,repeated,pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos legal.1 _) legal.2

theorem rest (p : ℝ) (n k : ℕ) :
    drive 1 (trace p (trace p 0 1 n) 0 k) = 1 - p^k*(1-p^n) := by
  rw [acquisition,closed]
  simp [drive,novelty]

theorem rebound {p : ℝ} (legal : p ∈ Set.Ico (0:ℝ) 1) {n k : ℕ}
    (used : 0 < n) (pause : 0 < k) :
    drive 1 (trace p 0 1 n) < drive 1 (trace p (trace p 0 1 n) 0 k) := by
  rw [repeated,rest]
  have low := pow_lt_one₀ legal.1 legal.2 used.ne'
  have gap := pow_lt_one₀ legal.1 legal.2 pause.ne'
  nlinarith [mul_pos (sub_pos.mpr low) (sub_pos.mpr gap)]

theorem no_drive (h : ℝ) : drive 0 h = 0 := by simp [drive]

/-- At fixed input, a sufficiently long pause can make a familiar
input more salient than a truly new, weaker one. -/
theorem false_novelty :
    drive 0.6 0 < drive 1 (trace 0.5 (trace 0.5 0 1 4) 0 2) := by
  rw [rest]
  norm_num [drive,novelty]

theorem alias_collision (p : ℝ) (n : ℕ) :
    ∃ encode : Bool → ℝ, encode true = encode false ∧
      drive (encode false) (trace p 0 (encode true) n) = p^n :=
  ⟨fun _ => 1,rfl,repeated p n⟩

end
end Research.LocalDynamics.Habituation
