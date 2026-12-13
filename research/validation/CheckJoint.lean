import Research

/-! Regressionen für LR-0061. Die Beispiele benutzen die öffentliche
Forschungsschnittstelle und halten Netz, Protokoll und Schwellen fest. -/

namespace Research.Validation

/- Im Diagramm zeigt der Pfeil vom Ziel zur Voraussetzung. Der Vergleich
prüft auch vergessene und doppelt eingetragene Pfeile in der Dokumentation. -/
private def diagram : List (String × String) :=
  ((include_str "../GOALS.md").splitOn "\n").filterMap fun line =>
    match line.trimAscii.toString.splitOn " --> " with
    | [goal, prereq] => some (prereq, goal)
    | _ => none

#guard diagram.length == dependencyEdges.length && dependencyEdges.all diagram.contains

example : (∀ goal ∈ goalNames, goal ≠ "") ∧ goalNames.length = 21 ∧
    dependencyEdges.Nodup ∧ dependencyEdges.length = 14 ∧ ("G1","G2") ∉ dependencyEdges ∧
    ("G2","G3") ∉ dependencyEdges := by decide

example {Obs : Type} (s : System Obs) (gap : ℝ) (h : GoalHolds s gap "G11") : G1 s gap :=
  Depends.sound (a := "G1") (b := "G11") (s := s) (gap := gap)
    (.chain (b := "G10") (.direct (by decide)) (.direct (by decide))) h

/-- Vier vollständige Vorgänger reichen nach zwei Schritten für höchstens
16 einzeln wirksame Quellen, auch in einem beliebig großen Netz. -/
example {Node State : Type} [DecidableEq Node] {parents : Node → Finset Node}
    {step : (Node → State) → Node → State} (localStep : Scaling.LocalStep parents step)
    (degree : ∀ v, (parents v).card ≤ 4) (v : Node) (src : Finset Node) (many : 17 ≤ src.card) :
    ¬ ∀ u ∈ src, ∃ x y : Node → State,
      (∀ j, j ≠ u → x j = y j) ∧ step^[2] x v ≠ step^[2] y v := by
  intro required
  have bound := Scaling.necessary_sources localStep degree 2 v src required
  omega

example : G8 (Cognitive.Bank.net 2) (Cognitive.Bank.access 2) ∧
    G9 (Cognitive.Bank.net 2) 0 1 (fun b => .put 1 (some b)) (.distract false) 1 1 := by
  have h := Cognitive.Bank.selective (k := 2) (by decide)
  exact ⟨h, h.implies_G9 (i := 0) (j := 1) (by decide)⟩

example : (∃ gap ε, JointAcquisition (Tam.system Tam.milestoneParams)
    [.a] [.b] .a .b 0 1 gap ε) ∧ (∀ gap, ¬ G5 (Tam.system Tam.milestoneParams) gap) := by
  obtain ⟨gap, ε, _, joint⟩ := Tam.milestone_joint_concrete
  refine ⟨⟨gap, ε, joint⟩, ?_⟩
  intro d h
  have eq := (Tam.G5_iff_zero (p := Tam.milestoneParams)
    (by norm_num [Tam.milestoneParams, Tam.Params.Valid])).mp ⟨d,h⟩
  norm_num [Tam.milestoneParams] at eq

/- Beim strikten Wechsel bleiben beide Gewichte ab dem ersten Paar über
oder auf der Erwerbsmarge. -/
open Tam in
example (n : ℕ) :
    let st := (system milestoneParams).run (rehearsal n)
    milestoneParams.gap ≤ st.wA ∧ milestoneParams.gap ≤ st.wB :=
  (rehearsal_iff (p := milestoneParams)
    (by norm_num [milestoneParams, Params.Valid])).mpr (by norm_num [milestoneParams]) n

open Cognitive.Pair in
example : JointLearning net available ∧ G5 net (1/8) ∧
    G9 net 0 1 (fun b => some (true, b)) none 3 1 :=
  ⟨joint_revision, continual, revisable⟩

example : G6stable Cognitive.Facets.net 1 := Cognitive.Facets.learned_grid.dependencies.2

/-- LR-0007 H-4. Ein exakter Gleichstand scheitert bereits an der
positiven Marge der ursprünglichen G6-Definition. -/
example {Obs : Type} (s : System Obs) {a b c : Obs} {gap : ℝ} (pos : 0 < gap)
    (tie : ∀ st, s.Reachable st →
      |s.respond st c - s.respond st a| = |s.respond st c - s.respond st b|) :
    ¬ s.CloserTo a b c gap := by
  rintro ⟨st, hr, closer⟩
  linarith [tie st hr]

end Research.Validation
