import Research.Model.RecruitedEvaluation

/-! # Lokaler Abgleich und Erhalt des Abrufs unter weiteren Reizen -/

namespace Research.RecruitedNetwork

private def trained : State := runWith .covered identitySeed trainingPairs

private def oldHidden (i : Fin 4) : Fin 8 := if i.val < 2 then 7 else 6
private def oldOutput (i : Fin 4) : Fin 4 := if i.val < 2 then 3 else 2

private theorem trained_input (i : Fin 8) (j : Fin 4) (hi : 6 ≤ i.val) :
    0 < trained.incoming i j ↔ i = oldHidden j := by
  revert i j
  decide

private theorem trained_output (i : Fin 4) (j : Fin 4) (hi : 2 ≤ i.val) :
    0 < trained.outgoing i (oldHidden j) ↔ i = oldOutput j := by
  revert i j
  decide

private theorem trained_occupied :
    (∀ i : Fin 8, 6 ≤ i.val → ¬ Vacant trained.incoming i) ∧
    (∀ i : Fin 4, 2 ≤ i.val → ¬ Vacant trained.outgoing i) := by decide

private def Protected (st : State) : Prop :=
  (∀ i : Fin 8, 6 ≤ i.val → ∀ j, 0 < st.incoming i j ↔ 0 < trained.incoming i j) ∧
  (∀ i : Fin 4, 2 ≤ i.val → ∀ j, 0 < st.outgoing i j ↔ 0 < trained.outgoing i j)

private theorem protected_step (st : State) (x : Signal 4) (hs : Protected st) :
    Protected (stepWith .covered identitySeed st x) := by
  constructor
  · intro i hi j
    have hocc : ¬ Vacant st.incoming i := by
      intro hv
      exact trained_occupied.1 i hi (fun k hk => hv k ((hs.1 i hi k).2 hk))
    exact (covered_occupied_input_support identitySeed st x i hocc j).trans (hs.1 i hi j)
  · intro i hi j
    have hocc : ¬ Vacant st.outgoing i := by
      intro hv
      exact trained_occupied.2 i hi (fun k hk => hv k ((hs.2 i hi k).2 hk))
    exact (occupied_output_support .covered identitySeed st x i hocc j).trans (hs.2 i hi j)

private theorem protected_run (xs : List (Signal 4)) :
    Protected (runWith .covered identitySeed (trainingPairs ++ xs)) := by
  have hfold (st : State) (hs : Protected st) (xs : List (Signal 4)) :
      Protected (xs.foldl (stepWith .covered identitySeed) st) := by
    induction xs generalizing st with
    | nil => exact hs
    | cons x xs ih => exact ih _ (protected_step st x hs)
  rw [runWith, List.foldl_append]
  exact hfold trained ⟨fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩ xs

private theorem recognizes_singleton (rule : MatchRule) (w : Synapses src dst)
    (cue : Fin src) (i : Fin dst) : Recognizes rule w (singleton cue) i ↔ 0 < w i cue := by
  have hm : Matches w (singleton cue) i ↔ 0 < w i cue := by
    constructor
    · rintro ⟨j, hp, hj⟩
      simpa [of_decide_eq_true hj] using hp
    · exact fun hp => ⟨cue, hp, by simp [singleton]⟩
  cases rule with
  | overlap => exact hm
  | covered =>
    change (Matches w (singleton cue) i ∧ ∀ j, singleton cue j = true → 0 < w i j) ↔ _
    exact ⟨fun h => hm.mp h.1,
      fun hp => ⟨hm.mpr hp, fun j hj => by simpa [of_decide_eq_true hj] using hp⟩⟩

private theorem activity_ranked_singleton (rule : MatchRule) (w : Synapses src dst)
    (cue : Fin src) (recruit : Bool) (i : Fin dst) (hi : 0 < w i cue)
    (hmax : ∀ j : Fin dst, 0 < w j cue → j.val ≤ i.val) :
    activity (Equiv.refl _) w (singleton cue) recruit rule = singleton i := by
  have hrec := (recognizes_singleton rule w cue i).mpr hi
  have hrank (j : Fin dst) (hj : j ≠ i) :
      drive (Equiv.refl _) w (singleton cue) recruit j rule <
        drive (Equiv.refl _) w (singleton cue) recruit i rule := by
    by_cases hjrec : Recognizes rule w (singleton cue) j
    · have hlt : j.val < i.val :=
        lt_of_le_of_ne (hmax j ((recognizes_singleton rule w cue j).mp hjrec))
          (fun e => hj (Fin.ext e))
      simp [drive, hrec, hjrec]
      omega
    · simp [drive, hrec, hjrec]
      split <;> omega
  have hon : activity (Equiv.refl _) w (singleton cue) recruit rule i = true :=
    decide_eq_true ⟨by simp [drive, hrec], hrank⟩
  funext j
  by_cases hj : j = i
  · subst j
    simp [hon, singleton]
  · have hoff : activity (Equiv.refl _) w (singleton cue) recruit rule j = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact (not_lt_of_ge (hrank j hj).le) ((of_decide_eq_true h).2 i (Ne.symm hj))
    simp [hoff, singleton, hj]

private theorem protected_readout (st : State) (hs : Protected st) (cue : Fin 4) :
    readoutWith .covered identitySeed st (singleton cue) = singleton (oldOutput cue) := by
  have hhide : 6 ≤ (oldHidden cue).val := by unfold oldHidden; split <;> decide
  have hout : 2 ≤ (oldOutput cue).val := by unfold oldOutput; split <;> decide
  have hh (i : Fin 8) (hi : 6 ≤ i.val) : 0 < st.incoming i cue ↔ i = oldHidden cue :=
    (hs.1 i hi cue).trans (trained_input i cue hi)
  have ho (i : Fin 4) (hi : 2 ≤ i.val) : 0 < st.outgoing i (oldHidden cue) ↔ i = oldOutput cue :=
    (hs.2 i hi (oldHidden cue)).trans (trained_output i cue hi)
  have hidden : hiddenActivityWith .covered identitySeed st (singleton cue) =
      singleton (oldHidden cue) := by
    apply activity_ranked_singleton .covered _ cue _ (oldHidden cue) ((hh _ hhide).mpr rfl)
    intro j hj
    by_contra! hlt
    have e := (hh j (hhide.trans hlt.le)).mp hj
    exact (Nat.lt_irrefl _ (e ▸ hlt))
  unfold readoutWith
  rw [hidden]
  apply activity_ranked_singleton .overlap _ (oldHidden cue) _ (oldOutput cue) ((ho _ hout).mpr rfl)
  intro j hj
  by_contra! hlt
  have e := (ho j (hout.trans hlt.le)).mp hj
  exact (Nat.lt_irrefl _ (e ▸ hlt))

/-- Nach Erwerb der ersten zwei disjunkten Paare bleibt jeder ihrer
Einzelreize am ursprünglichen Ausgang abrufbar, für jede weitere Reizfolge. -/
theorem covered_recall_preserved (seed : Seed) (xs : List (Signal 4)) (cue : Fin 4) :
    readoutWith .covered seed (runWith .covered seed (trainingPairs ++ xs)) (singleton cue) =
      singleton (seed.output.symm (if cue.val < 2 then 3 else 2)) := by
  let st := runWith .covered identitySeed (trainingPairs ++ xs)
  calc
    _ = readoutWith .covered (identitySeed.reindex seed.hidden seed.output)
        (st.reindex seed.hidden seed.output) (singleton cue) := by
      rw [← run_reindex identitySeed (trainingPairs ++ xs) seed.hidden seed.output .covered,
        identity_reindex]
    _ = _ := by
      rw [readout_reindex identitySeed st (singleton cue) seed.hidden seed.output .covered,
        protected_readout st (protected_run xs) cue, singleton_reindex]
      rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem covered_mixed_identity :
    readoutWith .covered identitySeed (runWith .covered identitySeed (trainingPairs ++ [pairInput 0 2]))
      (pairInput 0 2) = singleton 1 := by
  funext j
  fin_cases j <;> decide

/-- Das überlappende Paar bildet bei freier Kapazität einen dritten nativen
Ausgang. Der Satz über alte Einzelreize gilt auch für diese Lernfolge. -/
theorem covered_mixed_pair_new_output (seed : Seed) :
    readoutWith .covered seed (runWith .covered seed (trainingPairs ++ [pairInput 0 2]))
      (pairInput 0 2) = singleton (seed.output.symm 1) := by
  let xs := trainingPairs ++ [pairInput 0 2]
  let st := runWith .covered identitySeed xs
  calc
    _ = readoutWith .covered (identitySeed.reindex seed.hidden seed.output)
        (st.reindex seed.hidden seed.output) (pairInput 0 2) := by
      rw [← run_reindex identitySeed xs seed.hidden seed.output .covered, identity_reindex]
    _ = _ := by
      rw [readout_reindex identitySeed st (pairInput 0 2) seed.hidden seed.output .covered]
      change (fun j => readoutWith .covered identitySeed
          (runWith .covered identitySeed (trainingPairs ++ [pairInput 0 2]))
          (pairInput 0 2) (seed.output j)) = _
      rw [covered_mixed_identity, singleton_reindex]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem mixed_path_identity :
    let before := runWith .covered identitySeed trainingPairs
    let after := runWith .covered identitySeed (trainingPairs ++ [pairInput 0 2])
    before.incoming 5 0 = 0 ∧ before.incoming 5 2 = 0 ∧ before.outgoing 1 5 = 0 ∧
      0 < after.incoming 5 0 ∧ 0 < after.incoming 5 2 ∧ 0 < after.outgoing 1 5 := by decide

/-- Der zusätzliche Mischreiz bildet beide Eingangsafferenzen und die
dazugehörige Ausgangsafferenz an den zuvor gewichtslosen Stellen. -/
theorem covered_mixed_pair_forms_path (seed : Seed) :
    let hidden := seed.hidden.symm 5
    let output := seed.output.symm 1
    let before := runWith .covered seed trainingPairs
    let after := runWith .covered seed (trainingPairs ++ [pairInput 0 2])
    before.incoming hidden 0 = 0 ∧ before.incoming hidden 2 = 0 ∧ before.outgoing output hidden = 0 ∧
      0 < after.incoming hidden 0 ∧ 0 < after.incoming hidden 2 ∧ 0 < after.outgoing output hidden := by
  have hb := run_reindex identitySeed trainingPairs seed.hidden seed.output .covered
  have ha := run_reindex identitySeed (trainingPairs ++ [pairInput 0 2]) seed.hidden seed.output .covered
  rw [identity_reindex] at hb ha
  dsimp only
  rw [hb, ha]
  simpa only [State.reindex, Equiv.apply_symm_apply] using mixed_path_identity

/-- Der Informationsmaßstab auf den ursprünglichen Teilreizen bleibt unter
beliebigen weiteren Trainingsfolgen erhalten. -/
theorem covered_predictive_partition_preserved (seed : Seed) (xs : List (Signal 4)) :
    Knowledge.ArtificialIntelligence.PredictiveStates.MinimalPredictivePartitionTarget pairFuture
      (fun cue => readoutWith .covered seed (runWith .covered seed (trainingPairs ++ xs))
        (singleton cue)) := by
  have hr : (fun cue => readoutWith .covered seed (runWith .covered seed (trainingPairs ++ xs))
      (singleton cue)) = fun cue => readout seed (run seed trainingPairs) (singleton cue) := by
    funext cue
    exact (covered_recall_preserved seed xs cue).trans
      (disjoint_pair_output_recall_all_seeds seed cue).symm
  rw [hr]
  exact native_readout_exact_predictive_partition seed

/-- Eine Auswertung allein anhand der physischen Ausgangs-ID kann nicht
dieselbe benannte Reizklasse über alle Zellprioritäten dekodieren. -/
theorem no_seed_blind_class_decoder {α : Type*} (decode : Signal 4 → α) (a b : α) (hne : a ≠ b) :
    ¬ ∀ (seed : Seed) (cue : Fin 4),
      decode (readoutWith .covered seed (runWith .covered seed trainingPairs) (singleton cue)) =
        if cue.val < 2 then a else b := by
  intro h
  let swapped : Seed := ⟨Equiv.refl _, Equiv.swap 2 3⟩
  have hfirst : decode (singleton (3 : Fin 4)) = a := by
    have eq := covered_recall_preserved identitySeed [] 0
    simpa [identitySeed] using
      (congrArg decode eq).symm.trans (h identitySeed 0)
  have hsecond : decode (singleton (3 : Fin 4)) = b := by
    have eq := covered_recall_preserved swapped [] 2
    have hswap : swapped.output.symm 2 = 3 := by decide
    have eq' : readoutWith .covered swapped (runWith .covered swapped trainingPairs) (singleton 2) =
        singleton 3 := by
      simpa only [List.append_nil, show ¬ (2 : Fin 4).val < 2 by decide, if_false, hswap]
        using eq
    simpa only [show ¬ (2 : Fin 4).val < 2 by decide, if_false] using
      (congrArg decode eq').symm.trans (h swapped 2)
  exact hne (hfirst.symm.trans hsecond)

end Research.RecruitedNetwork
