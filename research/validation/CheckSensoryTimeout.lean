import Research.ActionChoice.SensoryTimeout

open Research.ActionChoice.SensoryTimeout

private def config : Timing := ⟨70_000, 2_000, 12_000⟩

-- False and true are two locally distinguishable contexts of the same motor.
private def training (context : Bool) : LocalHistory Bool :=
  ⟨some ⟨0, context⟩, some ⟨70_000, context⟩, some ⟨96_000, context⟩, []⟩

example :
    adjustment config {training false with copy := none} = none ∧
    adjustment config {training false with nextCandidate := none} = none ∧
    adjustment config {training false with copy := some ⟨70_001, false⟩} = none := by
  norm_num [training, config, adjustment, freshContext, due]

-- At the guard or deadline the packet does not veto. A spike from the
-- inhibitory relay before the actual committed time cannot be its effect.
example :
    brake config 400 (some 96_500)
      {training false with feedback := [⟨72_000, false⟩, ⟨82_000, false⟩]} = some (96_900, false) ∧
    brake config 400 (some 95_999) (training false) = none := by
  norm_num [training, config, brake, adjustment, freshContext, due, qualifies]

-- A useful effect vetoes a brake in its own channel. It does not erase
-- the evidence of a separate, inactive channel of the same motor.
example :
    brake config 400 (some 96_500) {training true with feedback := [⟨81_999, true⟩]} = none ∧
    brake config 400 (some 96_500) {training false with feedback := [⟨81_999, true⟩]} = some (96_900, false) := by
  norm_num [training, config, brake, adjustment, freshContext, due, qualifies]

-- A source spike at 81.999 ms can reach the veto one microsecond too late.
example :
    brake config 400 (some 96_500)
      (observe (training false) (fun p => some p) ⟨some ⟨81_999, false⟩, none⟩) = none ∧
    brake config 400 (some 96_500)
      (observe (training false) (fun p => some {p with tick := p.tick + 1})
        ⟨some ⟨81_999, false⟩, none⟩) = some (96_900, false) := by
  norm_num [training, config, observe, List.filterMap_cons, brake, adjustment, freshContext, due, qualifies]

-- In the absence of a local origin distinction, an unrelated pulse can veto too.
example :
    adjustment config (observe (training false) (fun p => some p) ⟨none, some ⟨81_999, false⟩⟩) =
      some (96_000, false, Direction.depress) := by
  norm_num [training, config, observe, List.filterMap_cons, adjustment, freshContext, due, qualifies]
