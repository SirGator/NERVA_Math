import Research.GoalsStrong
import Research.Necessary
import Research.Model.Sequential
import Research.Integration.JointReachability
import Research.Cognitive.WorkingMemory
import Research.Cognitive.Planning
import Research.Cognitive.Causality

/-! # Gegenbeispiele zu Quantoren und vermuteten Abhängigkeiten -/

namespace Research.Integration

/-- Der erste Reiz entscheidet unwiderruflich über den Zweig. -/
abbrev fork : System Bool where
  State := Option Bool
  initial := none
  advance := fun st b => st.or (some b)
  reading := fun _ => 0
  respond := fun st b => if st = some b then 1 else 0
  memory := fun _ _ => 0
  readout := fun _ => 0

def selected (b : Bool) (st : fork.State) := st = some b

theorem separate_not_joint :
    (∀ i, ∃ train : List Bool, ∀ tail, selected i (fork.run (train ++ tail))) ∧
    ¬ JointReachable fork selected := by
  constructor
  · intro i
    refine ⟨[i], ?_⟩
    intro tail
    rw [System.run_append]
    apply holds_after_tail fork (selected i) _ (fork.reachable_run [i]) (by rfl)
    rintro st _ h _
    unfold selected at h
    subst st
    rfl
  · rintro ⟨train, all⟩
    have := (all false).symm.trans (all true)
    contradiction

/-- Der umgekehrte Schluss von einem gelegentlichen Treffer auf
zuverlässige Trennung scheitert bereits im vorhandenen TAM. -/
theorem weak_only {p : Tam.Params} (hp : p.Valid) :
    G1 (Tam.system p) p.gap ∧ ¬ G1strong (Tam.system p) p.gap := by
  have pos := p.gap_pos hp
  constructor
  · refine ⟨pos, ⟨.a, .b, by decide, _, (Tam.system p).reachable_run [.a], ?_⟩⟩
    rw [Tam.respA, Tam.respB, Tam.run_a_wA p hp, Tam.run_a_wB p hp, sub_zero, abs_of_pos pos]
  · rintro ⟨_, x, y, _, sep⟩
    have h := sep _ (Tam.system p).reachable_initial
    cases x <;> cases y <;> simp at h <;> exact pos.not_ge h

abbrev staticCode : System Bool where
  State := Unit
  initial := ()
  advance := fun _ _ => ()
  reading := fun _ => 0
  respond := fun _ b => if b then 1 else 0
  memory := fun _ _ => 0
  readout := fun _ => 0

theorem strong_without_memory : G1strong staticCode 1 ∧ ¬ G2 staticCode 1 := by
  refine ⟨⟨by norm_num, false, true, by decide, ?_⟩, frozen_memory_no_G2 (by intros; rfl)
    (by norm_num)⟩
  intro st _
  norm_num

/-- Der Eingriffstest braucht keine richtige Ein-Schritt-Vorhersage vor
der ersten Erfahrung. Der Messwert ist hier konstant null. -/
theorem causal_without_prediction :
    G12 Causal.detector [some false, some true] 1 ∧ ¬ G4 Causal.detector 0 1 := by
  refine ⟨Causal.two_actions, ?_⟩
  rintro ⟨_, _, ⟨w⟩⟩
  obtain ⟨a, xs, he⟩ := List.exists_cons_of_ne_nil w.env_ne
  have first := w.predicts [] a xs he
  norm_num at first

namespace Script

abbrev Input := Bool ⊕ Option Bool

def tick : Bool ↪ Input := ⟨fun i => .inr (some i), by simp [Function.Injective]⟩

def task : GoalTask Input where
  experience b := [.inl b]
  waitFor := .inr none
  option := tick
  unseen := by simp [tick]

/-- Ein Zielbit und die letzte Ausgabe reichen für die beiden festen Routen. -/
abbrev net : System Input where
  State := Bool × Bool
  initial := (false,false)
  advance := fun st o => match o with
    | .inl b => (b, false)
    | .inr none => st
    | .inr (some t) => (st.1, xor st.1 t)
  reading := fun _ => 0
  respond := fun st o => match o with
    | .inr (some t) => if xor st.1 t then 1 else -1
    | _ => 0
  memory := fun _ _ => 0
  readout := fun st => if st.2 then 1 else -1

private theorem prepared (b : Bool) (n : ℕ) :
    net.run (task.prepared b n) = (b, false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold GoalTask.prepared at *
    rw [List.replicate_succ', ← List.append_assoc, System.run_append, ih]
    rfl

theorem two_steps_without_G8 :
    G16 net task tick 1 ∧ ∀ k (a : Access Input k), ¬ G8 net a := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    intro b n
    rw [prepared]
    have e (x : Bool) : tick x = Sum.inr (some x) := rfl
    cases b <;> norm_num [e]
  · intro k a h
    let i : Fin k := ⟨0, h.positive⟩
    have out := (h.readCue _ net.reachable_initial i).1
    rw [h.empty] at out
    change (if (net.advance net.initial (a.cue i)).2 then (1:ℝ) else -1) = 0 at out
    split at out <;> norm_num at out

end Script
end Research.Integration

namespace Research.Integration

/-- Eine Aktivierung wird für immer vermerkt, aber kein Reiz unterschieden. -/
abbrev latch : System Bool where
  State := Bool
  initial := false
  advance := fun _ _ => true
  reading := fun _ => 0
  respond := fun _ _ => 0
  memory := fun st _ => if st then 1 else 0
  readout := fun _ => 0

theorem memory_without_separation : G2 latch 1 ∧ ¬ G1 latch 1 := by
  constructor
  · have kept (tail : List Bool) : latch.run ([true] ++ tail) = true := by
      rw [System.run_append]
      exact holds_after_tail latch (fun st => st = true) (by intros; rfl)
        (latch.reachable_run [true]) rfl tail
    refine ⟨by norm_num, ⟨[true], 0, by norm_num, ?_⟩⟩
    intro tail
    rw [kept]
    norm_num
  · rintro ⟨_, ⟨_, _, _, _, _, h⟩⟩
    norm_num at h

/-- Die letzte Beobachtung belegt einen von zwei Kanälen. Ein leerer
Reiz löscht beide. Die beiden nichtleeren Proben liefern getrennte Antworten. -/
abbrev lastOnly : System (Option Bool) where
  State := Option Bool
  initial := none
  advance := fun _ o => o
  reading := fun _ => 0
  respond := fun _ o => if o = some true then 1 else 0
  memory := fun st k => if st = some (k == 1) then 1 else 0
  readout := fun st => if st = some true then 1 else 0

theorem association_without_persistence : G3 lastOnly 1 ∧ ∀ d, ¬ G2 lastOnly d := by
  constructor
  · refine ⟨by norm_num, ⟨[some false], [some true], [some false], [some true],
      some false, some true, 0, 1, by decide, by decide, by decide, by decide,
      ?_, ?_, ?_, ?_, ⟨_, lastOnly.reachable_initial, ?_⟩⟩⟩
    all_goals norm_num [System.run, System.runFrom]
  · rintro d ⟨pos, ⟨w⟩⟩
    have kept := w.persists [none]
    rw [System.run_append, System.runFrom_singleton] at kept
    change |lastOnly.memory lastOnly.initial w.k - lastOnly.memory lastOnly.initial w.k| ≥ d at kept
    rw [sub_self, abs_zero] at kept
    exact pos.not_ge kept

end Research.Integration
