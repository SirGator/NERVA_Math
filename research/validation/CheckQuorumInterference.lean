import Research.ActionChoice.QuorumInterference

open Research.ActionChoice.QuorumInterference
open scoped Classical

private def group : Finset (Fin 8) := Finset.univ

private theorem all_active : recruited group (fun _ => 0) = group := by
  ext i
  simp [recruited]

example {later : Fin 8 → ℝ} (exclusiveOther : (recruited group later).card < 6) :
    3 ≤ (recruited group (fun _ => 0) \ recruited group later).card := by
  have size := quorum_loss_bound group (old := fun _ => 0) exclusiveOther
  rw [all_active] at size ⊢
  simpa [group] using size

-- Exactly removing three of eight votes crosses the six-vote threshold.
example : (recruited group fun i => if i.val < 5 then 0 else -1).card = 5 := by
  have votes : (recruited group fun i => if i.val < 5 then 0 else -1) =
      (Finset.univ.filter fun i : Fin 8 => i.val < 5) := by
    ext i
    by_cases active : i.val < 5 <;> simp [group, recruited, active]
  rw [votes]
  decide

-- Equal or stronger excitation is insufficient if rival votes were already present.
example {L R : Finset (Fin 16)} {old boosted : Fin 16 → ℝ}
    (before : dual 6 L R old) (more : ∀ i ∈ L ∪ R, old i ≤ boosted i) :
    ¬ ((recruited R boosted).card < 6) :=
  not_lt.mpr (dual_persists before more).2
