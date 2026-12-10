import Research.Model.RecruitedForecastGrowth

/-! # Strukturelles Umlernen bei voller Kontaktquote -/

namespace Research.RecruitedForecastReplacement

variable {Source : Type*}

section Counting

variable [DecidableEq Source]

/-- Eine abweichende Beobachtung zählt für denselben Kandidaten. Ein
bestätigter Bestandskontakt oder eine fehlende Alternative löscht die Spur. -/
def observeAlternative (confirmed : Bool) (challenger : Option Source)
    (previous : Option (Source × ℕ)) : Option (Source × ℕ) :=
  if confirmed then none else
    challenger.map (fun source =>
      match previous with
      | some (prior, count) => (source, if prior = source then count + 1 else 1)
      | none => (source, 1))

/-- Ein Beobachtungsereignis mit einem anderen Kandidaten startet
eine neue Spur. Mehrere verschiedene Hinweise addieren sich nicht. -/
theorem different_challenger_restarts {first next : Source}
    (hne : first ≠ next) (n : ℕ) :
    observeAlternative false (some next) (some (first, n)) = some (next, 1) := by
  simp [observeAlternative, hne]

/-- Die Bestätigung des Bestandskontakts beendet eine bisherige
Konkurrenzspur auch dann, wenn eine Alternative beobachtet wird. -/
theorem confirmation_resets (candidate : Option Source) (previous : Option (Source × ℕ)) :
    observeAlternative true candidate previous = none := by
  rfl

/-- Ohne lokale Bestätigung gibt jede Folge gleicher abweichender
Beobachtungen genau die bisherige Zahl dieser Beobachtungen wieder. -/
theorem repeated_challenger_counts (source : Source) (n : ℕ) :
    (observeAlternative false (some source))^[n + 1] none = some (source, n + 1) := by
  induction n with
  | zero => simp [observeAlternative]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [observeAlternative]

/-- Eine Einfügung mit zeitgleich entferntem Bestandskontakt erhält
die Kardinalität des vollen lokalen Slots. -/
theorem full_replacement_preserves_quota {stored : Finset Source} {incumbent challenger : Source}
    (hinc : incumbent ∈ stored) (hnew : challenger ∉ stored) :
    (insert challenger (stored.erase incumbent)).card = stored.card := by
  have hoff : challenger ∉ stored.erase incumbent :=
    fun h => hnew (Finset.mem_of_mem_erase h)
  have hpos := Finset.card_pos.mpr ⟨incumbent, hinc⟩
  rw [Finset.card_insert_of_notMem hoff, Finset.card_erase_of_mem hinc]
  omega

end Counting

/-- Pausen ändern einen beobachtungsgetriebenen Zähler nicht. Der
darauf folgende Bestätigungsschritt sieht denselben Zustand. -/
theorem silence_preserves_evidence (previous : Option (Source × ℕ)) (silentTicks : ℕ) :
    (id : Option (Source × ℕ) → Option (Source × ℕ))^[silentTicks] previous = previous := by
  simp

/-- Eine Änderung des langen Pfads an einem Ziel lässt alle kurzen
Pfade sowie alle langen Pfade der anderen Ziele erhalten. -/
theorem replacement_preserves_other_paths {Target : Type*} [DecidableEq Target]
    (short long : Target → Source) (site : Target) (candidate : Source) :
    (∀ target, (short, Function.update long site candidate).1 target = short target) ∧
      (∀ target, target ≠ site →
        (short, Function.update long site candidate).2 target = long target) := by
  exact ⟨fun _ => rfl, fun _ different => Function.update_of_ne different _ _⟩

end Research.RecruitedForecastReplacement
