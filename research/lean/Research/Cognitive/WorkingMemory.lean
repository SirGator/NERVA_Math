import Research.Framework

/-! # Selektives Arbeitsgedächtnis (G8)

Die Tests lesen nur über einen Abrufreiz und den anschließenden Ausgabewert.
Der leere Platz ist von beiden gespeicherten Werten verschieden. -/

namespace Research

structure Access (Obs : Type) (k : ℕ) where
  slot : Fin k ↪ Channel
  put : Fin k → Option Bool → Obs
  cue : Fin k → Obs
  distract : Bool → Obs

def signal : Option Bool → ℝ
  | none => 0
  | some false => -1
  | some true => 1

variable {Obs : Type} {k : ℕ}

structure G8 (s : System Obs) (a : Access Obs k) : Prop where
  positive : 0 < k
  empty : ∀ i, s.memory s.initial (a.slot i) = 0
  distinct : a.distract false ≠ a.distract true
  write : ∀ st, s.Reachable st → ∀ i v,
    s.memory (s.advance st (a.put i v)) (a.slot i) = signal v
  other : ∀ st, s.Reachable st → ∀ i v j, j ≠ i →
    s.memory (s.advance st (a.put i v)) (a.slot j) = s.memory st (a.slot j)
  ignore : ∀ st, s.Reachable st → ∀ b,
    s.memory (s.advance st (a.distract b)) = s.memory st
  readCue : ∀ st, s.Reachable st → ∀ i,
    s.readout (s.advance st (a.cue i)) = s.memory st (a.slot i) ∧
    s.memory (s.advance st (a.cue i)) = s.memory st

variable {s : System Obs} {a : Access Obs k}

/-- Jede vollständige Belegung, einschließlich gezielt leerer Plätze,
ist aus jeder Vorgeschichte durch eine einzige gemeinsame Folge erreichbar. -/
theorem G8.load (h : G8 s a) (prior : List Obs) (values : Fin k → Option Bool) :
    ∃ xs : List Obs, ∀ i, s.memory (s.run (prior ++ xs)) (a.slot i) = signal (values i) := by
  suffices ∀ slots : Finset (Fin k), ∃ xs : List Obs, ∀ i ∈ slots,
      s.memory (s.run (prior ++ xs)) (a.slot i) = signal (values i) by
    simpa using this Finset.univ
  intro slots
  induction slots using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert i slots _ ih =>
    obtain ⟨xs, prev⟩ := ih
    refine ⟨xs ++ [a.put i (values i)], ?_⟩
    intro j hj
    rw [← List.append_assoc, System.run_append, System.runFrom_singleton]
    by_cases same : j = i
    · subst j
      exact h.write _ (s.reachable_run _) _ _
    · rw [h.other _ (s.reachable_run _) _ _ _ same]
      exact prev _ ((Finset.mem_insert.mp hj).resolve_left same)

/-- Nichtdestruktiver Abruf bleibt auch nach einer Folge beliebiger
Ablenkungen und Abrufe anderer Inhalte korrekt. -/
theorem G8.after_probes (h : G8 s a) (prior tail : List Obs)
    (allowed : ∀ o ∈ tail, (∃ b, o = a.distract b) ∨ ∃ i, o = a.cue i) (i : Fin k) :
    s.readout (s.advance (s.run (prior ++ tail)) (a.cue i)) =
      s.memory (s.run prior) (a.slot i) := by
  rw [(h.readCue _ (s.reachable_run _) i).1]
  induction tail using List.reverseRecOn with
  | nil => simp
  | append_singleton xs o ih =>
    have prev := ih (fun x hx => allowed x (by simp [hx]))
    rw [← List.append_assoc, System.run_append, System.runFrom_singleton]
    rcases allowed o (by simp) with ⟨b, rfl⟩ | ⟨j, rfl⟩
    · rw [h.ignore _ (s.reachable_run _), prev]
    · rw [(h.readCue _ (s.reachable_run _) j).2, prev]

namespace Cognitive.Bank

inductive Event (k : ℕ)
  | put (i : Fin k) (v : Option Bool)
  | cue (i : Fin k)
  | distract (b : Bool)

/-- Funktionale Vergleichsarchitektur mit lokal adressierten Plätzen.
Eine Weiterleitung an diese Plätze ist vorausgesetzt. -/
def access (k : ℕ) : Access (Event k) k where
  slot := ⟨Fin.val, Fin.val_injective⟩
  put := .put
  cue := .cue
  distract := .distract

noncomputable abbrev net (k : ℕ) : System (Event k) where
  State := (Fin k → Option Bool) × Option Bool
  initial := (fun _ => none, none)
  advance := fun st e => match e with
    | .put i v => (Function.update st.1 i v, none)
    | .cue i => (st.1, st.1 i)
    | .distract _ => (st.1, none)
  reading := fun _ => 0
  memory := fun st n => if h : n < k then signal (st.1 ⟨n, h⟩) else 0
  respond := fun st e => match e with
    | .cue i => signal (st.1 i)
    | _ => 0
  readout := fun st => signal st.2

theorem selective (hk : 0 < k) : G8 (net k) (access k) := by
  refine ⟨hk, ?_, by simp [access], ?_, ?_, ?_, ?_⟩
  · intro i
    simp [access, signal]
  · intro st _ i v
    simp [access]
  · intro st _ i v j ne
    simp [access, ne]
  · intros
    rfl
  · intro st _ i
    simp [access]

end Cognitive.Bank
end Research
