import Research.Cognitive.Composition

namespace Research.Scaling

/-- XOR erzwingt eine gemischte Differenz von mindestens vier Margen.
Ein beliebig breiter additiver Leser hat dagegen Differenz null. -/
theorem interaction_required {Obs : Type} {s : System Obs} {l r : Obs}
    {p : (Bool × Bool) ↪ Obs} {gap : ℝ} (h : G17 s l r p gap) :
    ∃ st, s.Reachable st ∧
      4 * gap ≤ s.respond st (p (true,false)) + s.respond st (p (false,true)) -
        s.respond st (p (false,false)) - s.respond st (p (true,true)) := by
  obtain ⟨_, _, train, _, _, _, _, _, table⟩ := h
  refine ⟨_, s.reachable_run train, ?_⟩
  have a := table true false
  have b := table false true
  have c := table false false
  have d := table true true
  simp only [Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at a b c d
  linarith

theorem additive_no_G17 {Obs : Type} (s : System Obs) (l r : Obs)
    (p : (Bool × Bool) ↪ Obs) (gap : ℝ)
    (add : ∀ st, s.Reachable st → ∃ f g : Bool → ℝ, ∀ x y,
      s.respond st (p (x,y)) = f x + g y) : ¬ G17 s l r p gap := by
  intro h
  obtain ⟨st, hr, required⟩ := interaction_required h
  obtain ⟨f, g, eq⟩ := add st hr
  simp only [eq] at required
  linarith [h.1]

namespace SumReader

abbrev Input := Bool ⊕ (Bool × Bool)

def pair : (Bool × Bool) ↪ Input := ⟨Sum.inr, Sum.inr_injective⟩

noncomputable abbrev net : System Input where
  State := Bool → ℝ
  initial := fun _ => 0
  advance := fun st e => match e with
    | .inl b => Function.update st b 1
    | .inr _ => st
  reading := fun _ => 0
  respond := fun st e => match e with
    | .inl b => st b
    | .inr (x,y) => (if x then st false else 0) + (if y then st true else 0)
  memory := fun st k => st (k == 1)
  readout := fun st => st false + st true

/-- Beide Einträge werden gelernt und am gemeinsamen Reiz exakt addiert.
Der Leser scheitert dennoch am logischen Test für dieselben Bausteine. -/
theorem sum_without_xor :
    G7 net 0 1 ∧ ∀ gap, ¬ G17 net (.inl false) (.inl true) pair gap := by
  constructor
  · refine ⟨le_rfl, by norm_num, ⟨[.inl false], [.inl true], [.inr (true,true)],
      0, 1, by decide, by decide, by decide, ?_, ?_, ?_, .inl false, .inl true,
      by decide, ⟨_, net.reachable_run [.inl false], ?_⟩⟩⟩
    all_goals norm_num [System.run, System.runFrom]
  · intro gap
    apply additive_no_G17
    intro st _
    exact ⟨fun x => if x then st false else 0, fun y => if y then st true else 0,
      fun _ _ => rfl⟩

end SumReader
end Research.Scaling
