import Research.Goals
import Research.Model.RecruitedTiming

/-! # Generalisierung bei lokal erlernten Ausgängen -/

namespace Research.RecruitedGeneralization

open RecruitedNetwork Reference.Coincidence

/-- Anzahl der Motorzellen, deren beobachtete Aktivität sich unterscheidet. -/
def motorDistance (left right : Signal n) : ℕ :=
  (Finset.univ.filter fun i => left i ≠ right i).card

/-- Zwei verschiedene eindeutige Ausgänge haben den festen Abstand zwei. -/
theorem distinct_motor_distance {a b : Fin n} (h : a ≠ b) :
    motorDistance (singleton a) (singleton b) = 2 := by
  have sets : (Finset.univ.filter fun i => singleton a i ≠ singleton b i) = {a, b} := by
    ext i
    by_cases ia : i = a
    · subst i
      simp [RecruitedNetwork.singleton, h]
    · by_cases ib : i = b
      · subst i
        simp [RecruitedNetwork.singleton, h.symm]
      · simp [RecruitedNetwork.singleton, ia, ib]
  rw [motorDistance, sets, Finset.card_pair h]

/-- Stille hat Abstand eins zu jedem einzelnen Ausgang und liefert
daher keine positive Trennmarge zwischen gespeicherten Klassen. -/
theorem silence_motor_distance (a : Fin n) :
    motorDistance (fun _ => false) (singleton a) = 1 := by
  have sets : (Finset.univ.filter fun i => false ≠ singleton a i) = {a} := by
    ext i
    simp [RecruitedNetwork.singleton]
  rw [motorDistance, sets, Finset.card_singleton]

/-- Ein bisher nicht gezeigter Zeitabstand erhält bei denselben beiden
Quellen den vollständigen nativen Ausgang, wenn beide Ankünfte im
geschlossenen Beobachtungsfenster liegen. -/
theorem within_window_motor_transfer (rule : MatchRule) (seed : Seed) (st : State)
    (a b : Fin 4) (start width offset : ℕ) (h : offset ≤ width) :
    readoutWith rule seed st (observe start width [⟨a, start⟩, ⟨b, start + offset⟩]) =
      readoutWith rule seed st (pairInput a b) := by
  have contained : ∀ event ∈ [⟨a, start⟩, ⟨b, start + offset⟩],
      start ≤ (event : Arrival (Fin 4)).time ∧ event.time ≤ start + width := by
    intro event member
    rcases List.mem_pair.mp member with rfl | rfl <;> simp [h]
  rw [observe_of_contained contained]
  congr 1
  funext k
  simp [sourceMask, pairInput, eq_comm]

/-- Die Menge der im Pool beobachteten Quellen muss von den positiven,
eingetroffenen Afferenzen derselben Zelle abgedeckt sein. -/
def coversVolley (seen positive : Finset Source) : Prop := seen.Nonempty ∧ seen ⊆ positive

theorem reject_pair_without_joint_support {Source : Type*} [DecidableEq Source]
    {a b : Source} {positive : Finset Source} (h : ¬ (a ∈ positive ∧ b ∈ positive)) :
    ¬ coversVolley ({a, b} : Finset Source) positive := by
  intro accepted
  exact h ⟨accepted.2 (by simp), accepted.2 (by simp)⟩

theorem covered_singleton_accepted {Source : Type*} [DecidableEq Source]
    {a : Source} {positive : Finset Source} (h : a ∈ positive) :
    coversVolley ({a} : Finset Source) positive := by
  exact ⟨⟨a, by simp⟩, by simpa using h⟩

private def bit (active : Bool) : ℝ := if active then 1 else 0

/-- Eine feste native Koordinate des diskreten rekrutierten Netzes.
Die Gewichtsaktualisierung bleibt die bereits definierte lokale Regel. -/
abbrev chosenMotorSystem : System (Signal 4) where
  State := RecruitedNetwork.State × Signal 4
  initial := (RecruitedNetwork.initial, fun _ => false)
  advance st cue := (step identitySeed st.1 cue, readout identitySeed st.1 cue)
  reading cue := ∑ i : Fin 4, bit (cue i)
  respond st cue := bit (readout identitySeed st.1 cue 3)
  memory st channel :=
    if h : channel < 4 then ∑ i : Fin 8, (st.1.outgoing ⟨channel, h⟩ i : ℝ) else 0
  readout st := bit (st.2 3)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem pair_a_on :
    readout identitySeed (run identitySeed trainingPairs) (pairInput 0 1) 3 = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem pair_b_off :
    readout identitySeed (run identitySeed trainingPairs) (pairInput 2 3) 3 = false := by decide

private theorem fold_network (cues : List (Signal 4))
    (st : RecruitedNetwork.State × Signal 4) :
    (cues.foldl chosenMotorSystem.advance st).1 = cues.foldl (step identitySeed) st.1 := by
  induction cues generalizing st with
  | nil => rfl
  | cons cue cues ih =>
    simp only [List.foldl_cons]
    rw [ih]

private theorem response_after_training (cue : Signal 4) :
    chosenMotorSystem.respond (chosenMotorSystem.run trainingPairs) cue =
      bit (readout identitySeed (run identitySeed trainingPairs) cue 3) := by
  change bit (readout identitySeed
    (trainingPairs.foldl chosenMotorSystem.advance chosenMotorSystem.initial).1 cue 3) = _
  rw [fold_network]
  rfl

private theorem g6_of_binary_responses {Obs : Type} (s : System Obs) {a b c : Obs}
    {train : List Obs} (ha : a ∈ train) (hb : b ∈ train) (hc : c ∉ train) (hne : a ≠ b)
    (ra : s.respond (s.run train) a = 1) (rb : s.respond (s.run train) b = 0)
    (rc : s.respond (s.run train) c = 1) :
    G6 s 1 := by
  let st := s.run train
  have hr := s.reachable_run train
  refine ⟨by norm_num, ⟨⟨train, a, b, c, ha, hb, hc, hne, ⟨st, hr, ?_⟩, ⟨st, hr, ?_⟩⟩⟩⟩
  · rw [ra, rb]
    norm_num
  · rw [rc, ra, rb]
    norm_num

/-- Ein ungezeigter Teilreiz erhält an einem tatsächlich gelernten Ausgang
die Aktivität seines Paars und hat zu der anderen Klasse Abstand eins.
Beide Vergleiche verwenden den Zustand direkt nach demselben Training. -/
theorem g6_unseen_partial_cue : G6 chosenMotorSystem 1 := by
  apply g6_of_binary_responses chosenMotorSystem
    (a := pairInput 0 1) (b := pairInput 2 3) (c := singleton 0) (train := trainingPairs)
  · simp [trainingPairs]
  · simp [trainingPairs]
  · intro hm
    rcases List.mem_pair.mp hm with hm | hm
    · exact (by decide : singleton (0 : Fin 4) 1 ≠ pairInput 0 1 1) (congrFun hm 1)
    · exact (by decide : singleton (0 : Fin 4) 2 ≠ pairInput 2 3 2) (congrFun hm 2)
  · intro he
    exact (by decide : pairInput 0 1 0 ≠ pairInput 2 3 0) (congrFun he 0)
  · rw [response_after_training, pair_a_on]
    rfl
  · rw [response_after_training, pair_b_off]
    rfl
  · rw [response_after_training, disjoint_pair_output_recall]
    rfl

end Research.RecruitedGeneralization
