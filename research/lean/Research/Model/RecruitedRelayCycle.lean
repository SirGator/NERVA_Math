import Research.Model.RecruitedRelayExchange

/-! # Voll belegte Relaiszyklen und unabhängige Kandidatendomänen -/

namespace Research.RecruitedRelayCycle

open Research.RecruitedRelayExchange

variable {Slot : Type*}

/-- An jedem Platz kann die eigene Bindung abgehen und die des Vorgängers ankommen. -/
def feasible (next : Equiv.Perm Slot) (moves : Slot → Bool) : Prop :=
  ∀ slot, fits 1 ⟨1, (moves slot).toNat, (moves (next.symm slot)).toNat⟩

/-- Ein voller Zielplatz übernimmt seinen Vorgänger nur, wenn er selbst freigibt. -/
theorem follow {next : Equiv.Perm Slot} {moves : Slot → Bool}
    (valid : feasible next moves) {slot : Slot} (starts : moves slot = true) :
    moves (next slot) = true := by
  have room := valid (next slot)
  simp [fits, Equiv.symm_apply_apply, starts, Bool.toNat] at room
  cases h : moves (next slot) <;> simp_all

/-- Zulässige Freigaben werden entlang der ganzen Umlaufbahn weitergegeben. -/
theorem follow_iterate {next : Equiv.Perm Slot} {moves : Slot → Bool}
    (valid : feasible next moves) {slot : Slot} (starts : moves slot = true) (n : ℕ) :
    moves ((next^[n]) slot) = true := by
  induction n with
  | zero => exact starts
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact follow valid ih

/-- Jeder einzelne Umlauf enthält entweder ausschließlich oder überhaupt keine Abgänge. -/
theorem full_cycle_all_or_none {next : Equiv.Perm Slot} (moves : Slot → Bool)
    (connected : ∀ a b, ∃ n : ℕ, (next^[n]) a = b) :
    feasible next moves ↔ (∀ slot, moves slot = true) ∨ (∀ slot, moves slot = false) := by
  classical
  constructor
  · intro valid
    by_cases active : ∃ slot, moves slot = true
    · obtain ⟨slot, starts⟩ := active
      left
      intro target
      obtain ⟨n, hn⟩ := connected slot target
      rw [← hn]
      exact follow_iterate valid starts n
    · right
      intro slot
      cases h : moves slot
      · rfl
      · exact (active ⟨slot, h⟩).elim
  · rintro (active | stationary) slot
    · simp [fits, active, Bool.toNat]
    · simp [fits, stationary, Bool.toNat]

/-- Ein Teilzyklus mit einer fehlenden Freigabe und einer beantragten Abfahrt ist unzulässig. -/
theorem missing_release_blocks_cycle {next : Equiv.Perm Slot} (moves : Slot → Bool)
    (connected : ∀ a b, ∃ n : ℕ, (next^[n]) a = b)
    {active inactive : Slot} (starts : moves active = true) (missing : moves inactive = false) :
    ¬ feasible next moves := by
  intro valid
  rcases (full_cycle_all_or_none moves connected).mp valid with all | none
  · simpa [missing] using all inactive
  · simpa [starts] using none active

variable {Domain : Type*} [DecidableEq Domain]

/-- Ein Domänenlauf kann ausschließlich die Belegung seiner Zielplätze ändern. -/
def applyDomain (domainOf : Slot → Domain) (domain : Domain)
    (updated : Slot → ℕ) (previous : Slot → ℕ) : Slot → ℕ :=
  fun slot => if domainOf slot = domain then updated slot else previous slot

/-- Unabhängige Domänen können gleichzeitig oder in beliebiger Reihenfolge verbuchen. -/
theorem independent_domain_updates_commute (domainOf : Slot → Domain)
    {first second : Domain} (different : first ≠ second)
    (a b previous : Slot → ℕ) :
    applyDomain domainOf first a (applyDomain domainOf second b previous) =
      applyDomain domainOf second b (applyDomain domainOf first a previous) := by
  funext slot
  by_cases belongs : domainOf slot = first
  · simp [applyDomain, belongs, different]
  · simp [applyDomain, belongs]

end Research.RecruitedRelayCycle
