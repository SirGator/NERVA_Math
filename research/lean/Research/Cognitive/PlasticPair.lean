import Research.Cognitive.Metaplasticity
import Research.Integration.JointReachability

/-! # Zwei lokale Kontakte mit Bestätigung und Richtungswechsel

Referenzversuch mit getrennt eintreffenden, normierten Vorschlägen ±1
und reizlosen Schritten. Die Adressierung ist eine Eingangsannahme,
kein Satz über ihre Entstehung. -/

namespace Research.Cognitive.Pair

open PlasticMemory

abbrev Contact := ℤ × ℚ
abbrev Input := Option (Bool × Bool)

def level (b : Bool) : ℚ := if b then 1 else -1

def step (st : Bool → Contact) (o : Input) (i : Bool) : Contact :=
  match o with
  | none => st i
  | some (j, b) => if i = j then adapt (level b) (st i) else st i

noncomputable abbrev net : System Input where
  State := Bool → Contact
  initial := fun _ => (0, 0)
  advance := step
  reading := fun o => match o with
    | none => 0
    | some (_, b) => level b
  memory := fun st k => match k with
    | 0 => (st false).2
    | 1 => (st true).2
    | _ + 2 => 0
  respond := fun st o => match o with
    | none => 0
    | some (i, _) => (st i).2
  readout := fun st => (st false).2 + (st true).2

/-- Nach der ersten Aktivierung gibt es nur diese Zwischenwerte. -/
def Active (x : Contact) : Prop :=
  (-3 ≤ x.1 ∧ x.1 ≤ 3 ∧ (x.2 = 1 ∨ x.2 = -1)) ∨
  x = (2, 1/2) ∨ x = (1, 1/2) ∨ x = (1, 1/8) ∨
  x = (-2, -1/2) ∨ x = (-1, -1/2) ∨ x = (-1, -1/8)

private theorem active_step {x : Contact} (h : Active x) (b : Bool) :
    Active (adapt (level b) x) := by
  rcases h with h | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨u, w⟩ := x
    change -3 ≤ u ∧ u ≤ 3 ∧ (w = 1 ∨ w = -1) at h
    obtain ⟨lo, hi, rfl | rfl⟩ := h <;> interval_cases u <;> cases b <;>
      norm_num [Active, adapt, level, publish, direction, advance, gain]
  all_goals cases b <;> norm_num [Active, adapt, level, publish, direction, advance, gain]

private theorem magnitude {x : Contact} (h : Active x) : (1:ℝ)/8 ≤ |(x.2 : ℝ)| := by
  rcases h with ⟨_, _, h | h⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [*]

private theorem retained (i : Bool) (tail : List Input) :
    Active (net.run ([some (false, true), some (true, true)] ++ tail) i) := by
  rw [System.run_append]
  apply holds_after_tail net (fun st => Active (st i)) _ (net.reachable_run _)
  · cases i <;> norm_num [System.run, System.runFrom, net, step, Active, adapt, level,
      publish, direction, advance, gain]
  intro st _ ha o
  change Active (step st o i)
  rcases o with _ | ⟨j, b⟩
  · exact ha
  · simp only [step]
    split
    · exact active_step ha b
    · exact ha

/-- Test am selben Zustand. Jeder aktive Kontakt muss weiter selektiv
revidierbar sein. Bei einer Korrektur bleibt einschließlich des lokalen
Schutzstatus der jeweils andere Kontakt unverändert. -/
def available (i : Bool) (st : net.State) : Prop :=
  1/8 ≤ |((st i).2 : ℝ)| ∧ ∀ b : Bool,
    let next := net.runFrom st (List.replicate 3 (some (i,b)))
    (next i).2 = level b ∧ next (!i) = st (!i)

private theorem confirms (st : net.State) (i b : Bool)
    (lo : -3 ≤ (st i).1) (hi : (st i).1 ≤ 3) :
    (net.runFrom st (List.replicate 3 (some (i,b))) i).2 = level b := by
  simpa only [net, System.runFrom, List.replicate_succ, List.replicate_zero,
    List.foldl_cons, List.foldl_nil, step, ↓reduceIte] using
    three_confirmations (st i).1 (st i).2 (level b) lo hi

theorem joint_revision : JointLearning net available := by
  refine ⟨inferInstance, ?_, [some (false, true), some (true, true)], ?_⟩
  · intro i h
    have := h.1
    norm_num at this
  intro tail i
  have act := retained i tail
  have bounds : -3 ≤ (net.run ([some (false,true), some (true,true)] ++ tail) i).1 ∧
      (net.run ([some (false,true), some (true,true)] ++ tail) i).1 ≤ 3 := by
    rcases act with ⟨lo, hi, _⟩ | he | he | he | he | he | he
    · exact ⟨lo, hi⟩
    all_goals rw [he]; norm_num
  refine ⟨magnitude act, fun b => ⟨confirms _ i b bounds.1 bounds.2, ?_⟩⟩
  cases i <;> rfl

theorem continual : G5 net (1/8) := by
  refine ⟨by norm_num, ⟨[some (false, true)], [some (true, true)], 0, 1, by decide,
    ?_, ?_, ?_, ?_, some (false, true), some (true, true), by decide, ?_⟩⟩
  · norm_num [net, step, adapt, level, publish, direction, gain]
  · simpa only [net, Rat.cast_zero, sub_zero, List.cons_append, List.nil_append, List.append_nil, ge_iff_le] using magnitude (retained false [])
  · simpa only [net, Rat.cast_zero, sub_zero, List.cons_append, List.nil_append, List.append_nil, ge_iff_le] using magnitude (retained true [])
  · intro tail
    simpa only [net, Rat.cast_zero, sub_zero, List.cons_append, List.nil_append, List.append_nil, ge_iff_le] using magnitude (retained false tail)
  · refine ⟨_, net.reachable_run [some (false, true)], ?_⟩
    norm_num [net, step, adapt, level, publish, direction, gain]

private theorem hold_steps (st : net.State) (n : ℕ) :
    net.runFrom st (List.replicate n none) = st := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, System.runFrom_cons]
    exact ih

/-- Dieselbe Regel hält das erste Vorzeichen bei beliebigen Änderungen
am zweiten Kontakt und erlaubt dort auch wiederholte Korrekturen. -/
theorem revisable : G9 net 0 1 (fun b => some (true, b)) none 3 1 := by
  let first : List Input := [some (false, true)]
  refine ⟨by norm_num, by decide, by decide, first, rfl, ?_⟩
  intro past allowed
  have inv : (net.run (first ++ past) false).2 = 1 ∧
      -3 ≤ (net.run (first ++ past) true).1 ∧ (net.run (first ++ past) true).1 ≤ 3 := by
    induction past using List.reverseRecOn with
    | nil => norm_num [first, net, step, adapt, level, publish, direction, gain]
    | append_singleton xs o ih =>
      have prev := ih (fun x hx => allowed x (by simp [hx]))
      rw [← List.append_assoc, System.run_append, System.runFrom_singleton]
      rcases allowed o (by simp) with rfl | ⟨b, rfl⟩
      · exact prev
      · exact ⟨prev.1, bounded_history _ _⟩
  constructor
  · change (↑(0:ℚ) : ℝ) + 1 ≤ ((net.run (first ++ past) false).2 : ℝ)
    rw [inv.1]
    norm_num
  intro b delay
  dsimp only
  rw [System.run_append, hold_steps, System.run_append]
  have eq := confirms (net.run (first ++ past)) true b inv.2.1 inv.2.2
  change if b then (↑(0:ℚ) : ℝ) + 1 ≤ (_ : ℚ) else ((_ : ℚ) : ℝ) ≤ ↑(0:ℚ)
  rw [eq]
  cases b <;> norm_num [level]

end Research.Cognitive.Pair
