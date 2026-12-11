import Research.Model.GuiScaling
import NERVA.Dynamics.Decay

/-! Structural invariants for the distributed recurrent interface.
Ranks refer to permutations of sensor IDs and processing IDs. Spike
generation, synaptic efficacy and navigation accuracy are separate tests. -/

namespace Research.GuiRouting

/-- Assign consecutive slots to each sensor. At least four slots per
channel, enough slots to reach even the last processing cell. -/
def budget (channels cells : Nat) : Nat :=
  max (Research.GuiScaling.visualContacts channels) cells

def offset (channels cells sensor : Nat) : Nat :=
  sensor * (budget channels cells / channels) + min sensor (budget channels cells % channels)

theorem offset_last {channels cells : Nat} (hc : 0 < channels) :
    offset channels cells channels = budget channels cells := by
  unfold offset
  rw [Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt (budget channels cells) hc)), Nat.div_add_mod]

theorem spread {channels cells s : Nat} :
    let q := budget channels cells / channels
    offset channels cells s + q ≤ offset channels cells (s+1) ∧
    offset channels cells (s+1) ≤ offset channels cells s + q + 1 := by
  unfold offset
  rw [Nat.succ_mul]
  omega

/-- Every processing cell has a direct visual contact. Shuffling changes
the identities, but a permutation visits each rank exactly once. -/
theorem covers {channels cells i : Nat} (hc : 0 < channels) (hi : i < cells) :
    ∃ s < channels, ∃ slot, offset channels cells s ≤ slot ∧
      slot < offset channels cells (s+1) ∧ slot % cells = i := by
  have aux (n : Nat) (h : i < offset channels cells n) :
      ∃ s < n, offset channels cells s ≤ i ∧ i < offset channels cells (s+1) := by
    induction n with
    | zero => simp [offset] at h
    | succ n ih =>
      by_cases earlier : i < offset channels cells n
      · obtain ⟨s, lt, lo, up⟩ := ih earlier
        exact ⟨s, by omega, lo, up⟩
      · exact ⟨n, by omega, by omega, h⟩
  have last : i < offset channels cells channels := by
    rw [offset_last hc]
    exact Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)
  obtain ⟨s, lt, lo, up⟩ := aux channels last
  exact ⟨s, lt, i, lo, up, Nat.mod_eq_of_lt hi⟩

/-- The extra guard is checked in addition to the existing utility and
duration test on recurrent edges. No evidence is available until a
presynaptic arrival and a postsynaptic evaluation have both occurred. -/
def mayPrune (candidate arrival evaluation : Bool) : Bool :=
  candidate && arrival && evaluation

theorem unobserved_retained (c a e : Bool) (missing : a = false ∨ e = false) :
    mayPrune c a e = false := by
  rcases missing with h | h <;> simp [mayPrune, h]

theorem observed_unchanged (c : Bool) : mayPrune c true true = c := by
  simp [mayPrune]

/-- A direct sensory → processing → motor path is structurally preserved
when only internal edges are eligible for pruning. -/
theorem via_relay {Cell : Type} (core : Cell → Prop) (before after : Cell → Cell → Prop)
    (internal : ∀ a b, before a b → ¬after a b → core a ∧ core b)
    {sensor relay motor : Cell} (s : ¬core sensor) (m : ¬core motor)
    (input : before sensor relay) (output : before relay motor) :
    after sensor relay ∧ after relay motor := by
  constructor
  · exact Classical.byContradiction fun h => s (internal _ _ input h).1
  · exact Classical.byContradiction fun h => m (internal _ _ output h).2

/-- For an interface no longer than the chosen spatial bound, setting
the length constant to five times the bound retains at least 80% of
the signal magnitude. This does not imply a postsynaptic spike. -/
theorem transmission_floor {distance bound : ℝ} (pos : 0 < bound)
    (within : distance ≤ bound) :
    4 / 5 ≤ NERVA.distanceAttenuation distance (5 * bound) := by
  have h : -(1 / 5 : ℝ) ≤ -distance / (5 * bound) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact le_trans (by linarith : 4 / 5 ≤ -distance / (5 * bound) + 1)
    (Real.add_one_le_exp _)

end Research.GuiRouting
