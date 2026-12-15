module

public import Research.Ladder.Exclusivity

@[expose] public section

/-! LR-0080. Original feature keys are bin * population + cell.
A bin-specific response is not a new physical cell. -/
namespace Research.Ladder.Timing

open Exclusivity

def key (n bin cell : ℕ) := bin * n + cell

theorem key_injective {n t u i j : ℕ} (a : i < n) (b : j < n)
    (same : key n t i = key n u j) : i = j ∧ t = u := by
  unfold key at same
  have eq := congrArg (· % n) same
  simp only [Nat.mul_mod_left,Nat.add_mod,zero_add,
    Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at eq
  have hn : 0 < n := by omega
  exact ⟨eq,Nat.eq_of_mul_eq_mul_right hn (by omega)⟩

theorem key_bound {n bins t i : ℕ} (a : i < n) (b : t < bins) : key n t i < bins*n := by
  have h := Nat.mul_le_mul_right n b
  rw [Nat.succ_mul] at h
  unfold key
  omega

def cells (n : ℕ) (t : Trial) : Trial :=
  ⟨fun i => (t.clean i).image (· % n),fun i => (t.dropout i).image (· % n)⟩

/-- Two bins in cell zero distinguish two stimuli despite complete
overlap in the coarser cell representation. -/
theorem one_cell_two_bins :
    ∃ t : Trial, (robust {0,1} t 0).Nonempty ∧ (robust {0,1} t 1).Nonempty ∧
      robust {0,1} (cells 2 t) 0 = ∅ ∧ robust {0,1} (cells 2 t) 1 = ∅ := by
  let r : Responses := fun i => if i = 0 then {0} else {2}
  exact ⟨⟨r,r⟩,by unfold r; decide⟩

theorem timing_jitter :
    ∃ t : Trial, (robust {0,1} (cells 2 t) 0).Nonempty ∧ robust {0,1} t 0 = ∅ := by
  let r : Responses := fun i => if i = 0 then {0} else {1}
  let s : Responses := fun i => if i = 0 then {2} else {1}
  exact ⟨⟨r,s⟩,by unfold r s; decide⟩

theorem temporal_novelty :
    ∃ before after : Trial, (gain {0,1} before after 0).Nonempty ∧
      gain {0,1} (cells 2 before) (cells 2 after) 0 = ∅ := by
  let r : Responses := fun i => if i = 0 then {0} else {1}
  let s : Responses := fun i => if i = 0 then {2} else {1}
  exact ⟨⟨r,r⟩,⟨s,s⟩,by unfold r s; decide⟩

end Research.Ladder.Timing
