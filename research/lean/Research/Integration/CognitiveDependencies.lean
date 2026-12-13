import Research.Dependencies
import Research.Cognitive.Planning
import Research.Cognitive.Causality
import Research.Cognitive.Curiosity
import Research.Cognitive.Abstraction
import Research.Cognitive.Attention
import Research.Cognitive.WorkingMemory
import Research.Cognitive.Metaplasticity
import Research.Cognitive.Metacognition
import Research.Cognitive.GoalFormation

/-! # Abhängigkeiten als Implikationen mit den jeweiligen Testparametern

Die Kanten gelten nur für die hier festgelegten funktionalen Tests.
Gleiche Nummern in einem informellen Entwicklungsplan sind kein Beweis. -/

namespace Research

variable {Obs : Type} {s : System Obs} {gap : ℝ}

/-- Ein zweiter, unabhängig beschreibbarer Platz erlaubt den
Korrekturtest mit nur einem Schreibreiz pro Änderung. -/
theorem G8.implies_G9 {k : ℕ} {a : Access Obs k} (h : G8 s a) {i j : Fin k} (ne : i ≠ j) :
    G9 s (a.slot i) (a.slot j) (fun b => a.put j (some b)) (a.distract false) 1 1 := by
  let first := [a.put i (some true)]
  refine ⟨by norm_num, a.slot.injective.ne ne, by decide, first, ?_, ?_⟩
  · exact h.other _ s.reachable_initial _ _ _ ne.symm
  intro past allowed
  constructor
  · rw [h.empty, zero_add]
    induction past using List.reverseRecOn with
    | nil =>
      have start := h.write _ s.reachable_initial i (some true)
      exact le_of_eq start.symm
    | append_singleton xs o ih =>
      have prev := ih (fun x hx => allowed x (by simp [hx]))
      rw [← List.append_assoc, System.run_append, System.runFrom_singleton]
      rcases allowed o (by simp) with rfl | ⟨b, rfl⟩
      · rwa [h.ignore _ (s.reachable_run _)]
      · rwa [h.other _ (s.reachable_run _) _ _ _ ne]
  intro b delay
  let train := first ++ past ++ [a.put j (some b)]
  have value : s.memory (s.run (train ++ List.replicate delay (a.distract false))) (a.slot j)
      = signal (some b) := by
    induction delay with
    | zero =>
      unfold train
      rw [List.replicate_zero, List.append_nil, System.run_append, System.runFrom_singleton]
      exact h.write _ (s.reachable_run _) _ _
    | succ n ih =>
      rw [List.replicate_succ', ← List.append_assoc, System.run_append,
        System.runFrom_singleton, h.ignore _ (s.reachable_run _), ih]
  dsimp only
  rw [h.empty, show List.replicate 1 (a.put j (some b)) = [a.put j (some b)] from rfl, value]
  cases b <;> norm_num [signal]

theorem G10.implies_G1 {g : Grid Obs} (h : G10 s g gap) : G1 s gap := by
  obtain ⟨hg, st, hr, _, sep, _⟩ := h
  exact ⟨hg, ⟨_, _, g.injective.ne (by decide : (false,false,false) ≠ (false,true,false)),
    st, hr, sep⟩⟩

theorem G11.dependencies {g : Grid Obs} (h : G11 s g gap) :
    G10 s g gap ∧ G6stable s gap := by
  obtain ⟨hg, _, train, ha, _, hb, hc, good⟩ := h
  refine ⟨⟨hg, _, s.reachable_run _, (good []).1⟩, hg, train, _, _, _, hb, ha,
    hc false, g.injective.ne (by decide), ?_⟩
  intro tail
  obtain ⟨⟨inv, sep, _⟩, _⟩ := good tail
  dsimp only
  rw [← inv true, sub_self, abs_zero, zero_add, abs_sub_comm]
  exact sep

theorem G13.implies_G1 {cue : Bool → Obs} {pair : (Bool × Bool) ↪ Obs}
    (h : G13 s cue pair gap) : G1 s gap := by
  obtain ⟨hg, st, hr, code, dist, select⟩ := h
  refine ⟨hg, ⟨pair (false,false), pair (true,false), pair.injective.ne (by decide),
    _, s.reachable_advance hr (cue false), ?_⟩⟩
  rw [select, select]
  exact dist

theorem G15.implies_G1 {task : GoalTask Obs} (h : G15 s task gap) : G1 s gap := by
  have cmp := h.2.2 true 0
  refine ⟨h.1, ⟨_, _, task.option.injective.ne (by decide : true ≠ false),
    _, s.reachable_run (task.prepared true 0), ?_⟩⟩
  exact le_trans (le_sub_iff_add_le'.mpr cmp) (le_abs_self _)

theorem G19.implies_G1 {domain : Set Obs} {ask : Obs → Obs} {err : ℝ}
    (h : G19 s domain ask err gap) : G1 s gap := by
  obtain ⟨_, hg, st, hr, ⟨x, hx, ok⟩, ⟨y, hy, bad⟩, calibrated⟩ := h
  have lo := (calibrated x hx).1 ok
  have hi := (calibrated y hy).2 bad
  refine ⟨hg, ⟨ask y, ask x, ?_, st, hr, ?_⟩⟩
  · intro eq
    rw [eq] at hi
    linarith
  · exact le_trans (by linarith) (le_abs_self _)

theorem G16.implies_G1 {task : GoalTask Obs} {tick : Bool ↪ Obs}
    (h : G16 s task tick gap) : G1 s gap := by
  refine ⟨h.1, ⟨_, _, tick.injective.ne (by decide : false ≠ true), _,
    s.reachable_run (task.prepared true 0), ?_⟩⟩
  have a := (h.2 true 0).1
  have b := (h.2 true 0).2.1
  simp only [↓reduceIte] at a b
  exact le_trans (by linarith [h.1]) (le_abs_self _)

theorem G20.implies_G1 {n : ℕ} {stim : Fin n ↪ Obs} {probe : (Fin n × Fin n) ↪ Obs}
    (h : G20 s stim probe gap) : G1 s gap := by
  obtain ⟨size, hg, _, train⟩ := h
  obtain ⟨p, win⟩ := train (Equiv.refl _)
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have ne : a ≠ b := by simp [a, b]
  have sep := win [] a (p b) (p.injective.ne ne.symm)
  refine ⟨hg, ⟨probe (a,p a), probe (a,p b),
    probe.injective.ne (by simp [p.injective.ne ne]), _, s.reachable_run (((List.finRange n).map (Equiv.refl _) ++ []).map stim), ?_⟩⟩
  exact le_trans (le_sub_iff_add_le'.mpr sep) (le_abs_self _)

/-- Ein Protokoll darf Reize umbenennen. Der Zustand und die Dynamik
bleiben die des getesteten Systems. -/
def System.via {Input : Type} (net : System Obs) (encode : Input ↪ Obs) : System Input where
  State := net.State
  initial := net.initial
  advance st x := net.advance st (encode x)
  reading x := net.reading (encode x)
  respond st x := net.respond st (encode x)
  memory := net.memory
  readout := net.readout

/-- Bedeutung der Knoten für Implikationen. Die Hilfsparameter sind hier
existenziell gebunden. Für einen gemeinsamen Erwerbsversuch müssen die
Tests vorab feststehen und am selben Zustand geprüft werden. -/
def GoalHolds (net : System Obs) (d : ℝ) : String → Prop
  | "G0" => ∃ bound, G0 net bound
  | "G1" => G1 net d
  | "G2" => G2 net d
  | "G3" => G3 net d
  | "G4" => ∃ err, G4 net err d
  | "G5" => G5 net d
  | "G6" => G6 net d
  | "G7" => ∃ err, G7 net err d
  | "G8" => ∃ (k : ℕ) (a : Access Obs k), G8 net a
  | "G9" => ∃ a b write hold n, G9 net a b write hold n d
  | "G10" => ∃ g, G10 net g d
  | "G11" => ∃ g, G11 net g d
  | "G12" => ∃ code plan, G12 (net.via code) plan d
  | "G13" => ∃ cue pair, G13 net cue pair d
  | "G14" => ∃ code, G14 (net.via code)
  | "G15" => ∃ task, G15 net task d
  | "G16" => ∃ task tick, G16 net task tick d
  | "G17" => ∃ l r p, G17 net l r p d
  | "G18" => ∃ a b err, G18 net a b err d
  | "G19" => ∃ domain ask err, G19 net domain ask err d
  | "G20" => ∃ (n : ℕ) (stim : Fin n ↪ Obs), ∃ probe, G20 net stim probe d
  | _ => False

/-- Jede gespeicherte Kante hat einen Beweis für dasselbe System mit
derselben Marge. Eine weitere Kante verlangt einen weiteren Beweis. -/
theorem edge_sound {a b : String} (edge : (a,b) ∈ dependencyEdges) :
    GoalHolds s gap b → GoalHolds s gap a := by
  simp only [dependencyEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at edge
  rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals simp only [GoalHolds]
  · exact G3_implies_G1
  · exact fun ⟨_, h⟩ => G4_implies_G1 h
  · exact G5_implies_G2
  · exact G5_implies_G1
  · exact G6_implies_G1
  · exact fun ⟨_, h⟩ => G7_implies_G1 h
  · exact fun ⟨_, h⟩ => G10.implies_G1 h
  · exact fun ⟨g, h⟩ => ⟨g, (G11.dependencies h).1⟩
  · exact fun ⟨_, h⟩ => (G6stable.transfer (G11.dependencies h).2).1
  · exact fun ⟨_, _, h⟩ => G13.implies_G1 h
  · exact fun ⟨_, h⟩ => G15.implies_G1 h
  · exact fun ⟨_, _, h⟩ => G16.implies_G1 h
  · exact fun ⟨_, _, _, h⟩ => G19.implies_G1 h
  · exact fun ⟨_, _, _, h⟩ => G20.implies_G1 h

theorem Depends.sound {a b : String} (path : Depends a b) :
    GoalHolds s gap b → GoalHolds s gap a := by
  induction path with
  | direct h => exact edge_sound h
  | chain _ _ ih₁ ih₂ => exact ih₁ ∘ ih₂

end Research
