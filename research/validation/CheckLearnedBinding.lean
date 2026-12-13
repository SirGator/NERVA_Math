import Research.Integration.LearnedBinding
import Research.Cognitive.ContextSupport
import Research.Cognitive.SpacingCollision

/-! LR-0067. Konkrete Regressionen für beide Abfragebelegungen und Grenzen. -/

namespace Research.Validation.Binding

open Research.Cognitive.RelativeBinding
open Research.Integration.LearnedBinding

example (first : Bool) (xs : List Nat) :
    let b := course first 0 1 2
    read (gate b first) xs = xs.head?.toList ∧
    read (gate b (!first)) xs = xs.getLast?.toList :=
  joint_transfer first (by decide) (by decide) (by decide) xs

-- Zwei gleiche Randmarken im Inneren und außen liefern zwei Vorschläge.
example : (scan none [some 4, some 5, none, some 7, some 5]).filterMap
    (route (gate (course false 0 1 2) true)) = [5, 5] := by decide

-- Wiederholung eines einzigen Lehrpaars bestätigt auch innere Nachbarn.
example :
    let b := lesson (lesson (fun _ _ _ => .empty) true 0 1) true 0 1
    read (gate b true) [0, 1] = [0, 0] := by decide

example (order tail : List Bool) (h : order.length = 24) (little : tail.length ≤ 6) :
    16 ≤ Cognitive.ContextSupport.score 0 (Cognitive.ContextSupport.balanced order ++ tail) :=
  Nat.le_trans (by decide : 16 ≤ 18) (Cognitive.ContextSupport.after_twenty_four order tail h little)

open Research.Cognitive.SpacingCollision

example (f : Window → Nat) :
    ¬ (StrictFirst f (strip 3 0 1 2) ∧ StrictFirst f (strip 1 0 1 2)) :=
  no_joint_local f 0 1 2

end Research.Validation.Binding
