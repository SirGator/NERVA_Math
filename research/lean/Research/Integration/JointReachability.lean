import Research.Goals

/-! # Gemeinsamer Erwerb in einem System

Ein Ziel ist ein Test am aktuellen Zustand. Die Auswertung darf Proben
vom selben Zustand aus starten, aber keine zweite Lernhistorie wählen.
Die Quantoren über Fortsetzungen schließen jeden Zwischenzeitpunkt ein.
-/

namespace Research

variable {Obs ι : Type} (s : System Obs) (goal : ι → s.State → Prop)

/-- Ein gemeinsamer Prüfzeitpunkt. -/
def JointReachable : Prop :=
  ∃ train : List Obs, ∀ i, goal i (s.run train)

/-- Alle Tests bleiben nach einem gemeinsamen Präfix erfüllt. -/
def JointPersistent : Prop :=
  ∃ train : List Obs, ∀ tail : List Obs, ∀ i, goal i (s.run (train ++ tail))

/-- Erwerb schließt eine leere Aufgabe und bereits eingebaute Erfolge aus.
Dauerhafte Randbedingungen wie G0 sind separat zu prüfen. -/
def JointLearning : Prop :=
  Nonempty ι ∧ (∀ i, ¬ goal i s.initial) ∧ JointPersistent s goal

/-- Auch nach beliebiger Vorgeschichte ist der dauerhafte Erwerb möglich. -/
def Recoverable : Prop :=
  ∀ prior : List Obs, ∃ train : List Obs, ∀ tail : List Obs, ∀ i,
    goal i (s.run (prior ++ train ++ tail))

theorem JointPersistent.reachable (h : JointPersistent s goal) :
    JointReachable s goal := by
  obtain ⟨train, h⟩ := h
  exact ⟨train, by simpa using h []⟩

/-- Die stärkere Aussage hat für endliche Zielmengen eine exakte Zerlegung.
Entscheidend ist der Start nach *jeder* bereits erreichten Vorgeschichte. -/
theorem recoverable_iff_each [Finite ι] :
    Recoverable s goal ↔ ∀ i, ∀ prior : List Obs, ∃ train : List Obs,
      ∀ tail : List Obs, goal i (s.run (prior ++ train ++ tail)) := by
  classical
  constructor
  · intro h i prior
    obtain ⟨train, good⟩ := h prior
    exact ⟨train, fun tail => good tail i⟩
  intro each prior
  let := Fintype.ofFinite ι
  suffices ∀ targets : Finset ι, ∃ train : List Obs, ∀ tail : List Obs,
      ∀ i ∈ targets, goal i (s.run (prior ++ train ++ tail)) by
    simpa using this Finset.univ
  intro targets
  induction targets using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert i targets _ ih =>
    obtain ⟨first, keep⟩ := ih
    obtain ⟨next, add⟩ := each i (prior ++ first)
    refine ⟨first ++ next, ?_⟩
    intro tail j hj
    rcases Finset.mem_insert.mp hj with rfl | old
    · simpa only [List.append_assoc] using add tail
    · simpa only [List.append_assoc] using keep (next ++ tail) j old

/-- Ein Einzelschrittnachweis reicht für beliebig lange Nachläufe. -/
theorem holds_after_tail (P : s.State → Prop)
    (step : ∀ st, s.Reachable st → P st → ∀ o, P (s.advance st o))
    {st : s.State} (hr : s.Reachable st) (h : P st) (tail : List Obs) :
    P (s.runFrom st tail) := by
  induction tail generalizing st with
  | nil => exact h
  | cons o tail ih =>
    rw [System.runFrom_cons]
    exact ih (s.reachable_advance hr o) (step st hr h o)

/-- Praktisches lokales Kriterium. Jede noch fehlende Fähigkeit lässt sich
aus dem aktuellen Zustand nachlernen. Jeder Schritt erhält die erreichten. -/
theorem joint_of_progress [Finite ι]
    (learn : ∀ i st, s.Reachable st → ¬ goal i st →
      ∃ xs : List Obs, goal i (s.runFrom st xs))
    (keep : ∀ i st, s.Reachable st → goal i st → ∀ o, goal i (s.advance st o)) :
    JointPersistent s goal := by
  have hr : Recoverable s goal := by
    apply (recoverable_iff_each s goal).mpr
    intro i prior
    have progress : ∃ xs : List Obs, goal i (s.run (prior ++ xs)) := by
      by_cases h : goal i (s.run prior)
      · exact ⟨[], by simpa⟩
      obtain ⟨xs, hx⟩ := learn i _ (s.reachable_run prior) h
      exact ⟨xs, by rwa [System.run_append]⟩
    obtain ⟨xs, hx⟩ := progress
    refine ⟨xs, fun tail => ?_⟩
    rw [System.run_append]
    exact holds_after_tail s _ (keep i) (s.reachable_run _) hx tail
  simpa [JointPersistent] using hr []

end Research
