module

public import Research.Conditioning.Context
public import Research.ActionChoice.Current

@[expose] public section

/-! LR-0087. A single added current. The novelty term compares the
old memory of the previous image to the residual. The last term
reads the branch selected by the current image after the update. -/
namespace Research.Conditioning.Motor
open Branch ActionChoice.Current

noncomputable section

def novelty (old : Memory) (s : ℝ) := max (read old - rest s) 0
def current (fluct immediate newSignal fatigue selected : ℝ) :=
  fluct + 0.1*immediate + 0.15*newSignal - 0.18*fatigue - 2*selected

theorem drive_bounds {v : Memory} {s : ℝ} (legal : valid v) (nonneg : 0 ≤ s) :
    novelty v s ∈ Set.Icc (0:ℝ) 1 := by
  have pos := (residual_box nonneg).1
  have upper := (read_box legal).2
  exact ⟨le_max_right _ _,max_le (by linarith) zero_le_one⟩

theorem silent_novelty {v : Memory} (legal : valid v) : novelty v 0 = 0 := by
  have r : rest 0 = 1 := by norm_num [rest]
  rw [novelty,r,max_eq_right (sub_nonpos.mpr (read_box legal).2)]

theorem opposite_sign :
    let old := (⟨0,1⟩ : Memory)
    0 < novelty old (1/2) ∧ read old < read (write (1/2) old) := by
  norm_num [novelty,Branch.read,rest,write,LocalDynamics.Association.mix]

theorem envelope {r i n a h : ℝ} (fluct : r ∈ Set.Icc (-0.4:ℝ) 0.4)
    (drive : i ∈ Set.Icc (0:ℝ) 1) (fresh : n ∈ Set.Icc (0:ℝ) 1)
    (load : a ∈ Set.Icc (0:ℝ) 4) (selected : h ∈ Set.Icc (0:ℝ) 1) :
    current r i n a h ∈ Set.Icc (-3.12:ℝ) 0.65 := by
  unfold current
  constructor <;> linarith [fluct.1,fluct.2,drive.1,drive.2,fresh.1,fresh.2,
    load.1,load.2,selected.1,selected.2]

theorem guaranteed_negative {r i n a h : ℝ} (fluct : r ≤ 0.4)
    (drive : i ≤ 1) (fresh : n ≤ 1) (load : 0 ≤ a) (strong : 0.325 < h) :
    current r i n a h < 0 := by unfold current; linarith

theorem substituted_read (r i n a h k : ℝ) :
    current r i n a k - current r i n a h = 2*(h-k) := by
  unfold current
  ring

theorem same_read_iff (r i n a h k : ℝ) :
    current r i n a k = current r i n a h ↔ k = h := by
  unfold current
  constructor <;> intro eq <;> linarith

theorem masked_loss (a b : ℝ) :
    ∃ detector : ℝ → ℝ → ℝ, detector a b = detector a 0 ∧
      rest (detector a b) = rest (detector a 0) :=
  ⟨fun x _ => x,rfl,rfl⟩

/-- Adding an unrelated simultaneous positive phasic drive lowers
the residual even though the action's own effect is unchanged. -/
theorem boundary_contamination (v : Memory) {s extra : ℝ}
    (own : 0 ≤ s) (outside : 0 < extra) :
    read (write (s+extra) v) < read (write s v) :=
  return_contrast v own (by linarith)

theorem no_source_test :
    ¬ ∃ detect : ℝ → Bool, ∀ own external : ℝ, 0 ≤ own → 0 ≤ external →
      (detect (rest (own+external)) = true ↔ 0 < own) := by
  rintro ⟨detect,h⟩
  have a := h 1 0 (by norm_num) (by norm_num)
  have b := h 0 1 (by norm_num) (by norm_num)
  simp at a b
  simp [a] at b

end
end Research.Conditioning.Motor
