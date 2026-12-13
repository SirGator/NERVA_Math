import Research.Cognitive.Composition
import Research.GoalsStrong
import Research.Integration.JointReachability

/-! # Abstraktion aus einem unvollständigen Reizfeld (G11) -/

namespace Research

variable {Obs : Type}

/-- Auf drei Ecken des Quadrats trainieren, die vierte in beiden
Abfragemodi zurückhalten. Die Feincodes bleiben auch beim Klassenwechsel
gleich. Die Hierarchie muss während des Lernens neu entstanden sein. -/
def G11 (s : System Obs) (g : Grid Obs) (gap : ℝ) : Prop :=
  0 < gap ∧ ¬ HierarchyAt s g gap s.initial ∧
  ∃ train : List Obs, g (false,false,false) ∈ train ∧ g (false,false,true) ∈ train ∧
    g (false,true,false) ∈ train ∧ (∀ mode, g (mode,true,true) ∉ train) ∧
    ∀ tail : List Obs,
      let st := s.run (train ++ tail)
      HierarchyAt s g gap st ∧
        ∀ f, s.respond st (g (true,false,f)) = s.respond st (g (true,true,f))

namespace Cognitive.Facets

abbrev Item := Bool × Bool × Bool
abbrev Seen := Bool → Bool → Bool

/-- Ein Eingang aktiviert seine lokale Spur. Die beiden projektiven
Leser verwenden dieselbe Koinzidenzbedingung mit vertauschten Achsen. -/
def mark (seen : Seen) (o : Item) (c f : Bool) : Bool :=
  seen c f || (c == o.2.1 && f == o.2.2)

def ready (seen : Seen) : Bool :=
  (seen false false && seen false true) || (seen true false && seen true true)

def transpose (seen : Seen) : Seen := fun f c => seen c f

noncomputable abbrev net : System Item where
  State := Seen
  initial := fun _ _ => false
  advance := mark
  reading := fun _ => 0
  memory := fun st k => if st (k % 4 ≥ 2) (k % 2 == 1) then 1 else 0
  respond := fun st o => if o.1 then
    (if ready (transpose st) && o.2.2 then 1 else 0)
    else (if ready st && o.2.1 then 1 else 0)
  readout := fun st => if ready st then 1 else 0

def grid : Grid Item := Function.Embedding.refl _

/-- Bedingte Konstruktion. Beide Eingangsachsen liegen bereits getrennt
vor. Gelernte Belegung schaltet die jeweilige Projektion frei. -/
theorem learned_grid : G11 net grid 1 := by
  let train : List Item := [(false,false,false), (false,false,true), (false,true,false)]
  refine ⟨by norm_num, ?_, train, by decide, by decide, by decide, ?_, ?_⟩
  · norm_num [HierarchyAt, grid, ready, transpose]
  · intro mode
    cases mode <;> decide
  intro tail
  have seen (c f : Bool) (start : net.run train c f = true) :
      net.run (train ++ tail) c f = true := by
    rw [System.run_append]
    apply holds_after_tail net (fun st => st c f = true) _ (net.reachable_run _) start
    intro st _ prev o
    change mark st o c f = true
    simp [mark, prev]
  have aa := seen false false rfl
  have ab := seen false true rfl
  have ba := seen true false rfl
  have coarse : ready (net.run (train ++ tail)) = true := by simp [ready, aa, ab]
  have fine : ready (transpose (net.run (train ++ tail))) = true := by
    simp [ready, transpose, aa, ba]
  change HierarchyAt net grid 1 (net.run (train ++ tail)) ∧ _
  simp only [HierarchyAt, grid, Function.Embedding.refl_apply, coarse, fine]
  norm_num

end Cognitive.Facets
end Research
