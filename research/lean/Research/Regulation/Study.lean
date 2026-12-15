module

public import Research.Regulation.PatternSeparation

@[expose] public section

/-! LR-0079. Arm contrasts are external observations. The denominator
of a mean over all trials must include one-sided and silent responses. -/
namespace Research.Regulation.Study

open AESM.GrowthEfficiency PatternSeparation

variable {ι : Type*}

def usable (t : Finset ι) (p : ι → Probe) : Finset ι :=
  t.filter (fun i => bilateral (p i))

def mean (t : Finset ι) (p : ι → Probe) : ℚ :=
  (∑ i ∈ t, effective (p i)) / t.card

theorem total_valid (t : Finset ι) (p : ι → Probe) :
    ∑ i ∈ usable t p, effective (p i) = ∑ i ∈ t, effective (p i) := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi off
  have stop : ¬ bilateral (p i) := fun b => off (Finset.mem_filter.mpr ⟨hi,b⟩)
  simp [effective,stop]

theorem valid_fraction (t : Finset ι) (p : ι → Probe) (has : (usable t p).Nonempty) :
    mean t p = (usable t p).card / (t.card:ℚ) * mean (usable t p) p := by
  have ok : 0 < (usable t p).card := Finset.card_pos.mpr has
  have all : 0 < t.card := Finset.card_pos.mpr (has.mono (Finset.filter_subset _ _))
  unfold mean
  rw [total_valid]
  field_simp

theorem activity_ceiling (t : Finset ι) (p : ι → Probe) :
    mean t p ≤ (usable t p).card / (t.card:ℚ) := by
  unfold mean
  rw [← total_valid]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := Finset.sum_le_sum (s:=usable t p) (fun i _ => (unit_interval (p i)).2)
  simpa using h

/-- The order alone can reverse after counting the omitted failures. -/
theorem conditional_reversal :
    ∃ (x y : Fin 2 → Probe), let t := Finset.univ
      mean (usable t y) y < mean (usable t x) x ∧ mean t x < mean t y := by
  let good : Probe := ⟨{0},{1}⟩
  let bad : Probe := ⟨∅,∅⟩
  let partialHit : Probe := ⟨{0,2},{1,2}⟩
  have one : effective good = 1 := (perfect _).mpr (by unfold good; decide)
  have off : effective bad = 0 := by simp [effective,bilateral,bad]
  have two : effective partialHit = 2/3 := by
    rw [ratio (by unfold partialHit; decide),
      show exclusiveCount partialHit = 2 by unfold partialHit; decide,
      show unionSize partialHit = 3 by unfold partialHit; decide]
    norm_num
  let x : Fin 2 → Probe := ![good,bad]
  let y : Fin 2 → Probe := fun _ => partialHit
  have hx : usable Finset.univ x = {0} := by unfold x good bad; decide
  have hy : usable Finset.univ y = Finset.univ := by unfold y partialHit; decide
  refine ⟨x,y,?_⟩
  dsimp only
  rw [hx,hy]
  norm_num [mean, Fin.sum_univ_two,x,y,one,off,two]

theorem gain_beyond_baseline (treatment0 treatment1 control0 control1 : ℚ) :
    control1-control0 < treatment1-treatment0 ↔
      treatment0-control0 < treatment1-control1 := by constructor <;> intro h <;> linarith

end Research.Regulation.Study
