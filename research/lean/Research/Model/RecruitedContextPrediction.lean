import Research.Goals

/-! # Kontextabhängige Vorhersage aus zwei lokalen Ankünften -/

namespace Research.RecruitedContextPrediction

/-- Derselbe skalare Vorhersagewert kann zwei verschiedene Ziele nur mit
einer Fehlerschranke abdecken, die mindestens die halbe Zieldistanz beträgt. -/
theorem shared_readout_error_bound {prediction a b err : ℝ}
    (ha : |prediction - a| ≤ err) (hb : |prediction - b| ≤ err) :
    |a - b| ≤ 2 * err := by
  calc
    |a - b| ≤ |a - prediction| + |prediction - b| := abs_sub_le a prediction b
    _ ≤ 2 * err := by rw [abs_sub_comm a prediction]; linarith

/-- Eine einzelne nach oben beschränkte Afferenz bleibt unter der Schwelle.
Die rechtzeitig eintreffende Summe zweier Gewichte kann sie überschreiten. -/
theorem both_afferents_needed {long short bound threshold : ℝ}
    (hl : long ≤ bound) (hs : short ≤ bound) (hbound : bound < threshold)
    (hpair : threshold ≤ long + short) :
    long < threshold ∧ short < threshold ∧ threshold ≤ long + short :=
  ⟨hl.trans_lt hbound, hs.trans_lt hbound, hpair⟩

/-- Der längere Pfad verschiebt die frühere Beobachtung zur Ankunft der
kürzeren Afferenz. Beide Ankünfte liegen vor dem möglichen Folgereiz. -/
theorem two_delay_paths_align {motorLatency shortDelay interval : ℕ}
    (h : motorLatency + shortDelay < interval) :
    motorLatency + (shortDelay + interval) = interval + motorLatency + shortDelay ∧
      motorLatency + (shortDelay + interval) < 2 * interval := by
  omega

private abbrev Cue := Fin 8
private abbrev TimedCue := Cue × ℤ
private abbrev Event := Option TimedCue

private structure Tissue where
  older : Option TimedCue
  latest : Option TimedCue
  long : Cue → Cue → Bool
  short : Cue → Cue → Bool

private def cold : Tissue :=
  ⟨none, none, fun _ _ => false, fun _ _ => false⟩

private def confirm (known : Cue → Cue → Bool) (source : Option TimedCue) (target : Cue) :
    Cue → Cue → Bool :=
  fun i j => known i j || (source.map Prod.fst == some i && target == j)

private def step (state : Tissue) (event : Event) : Tissue :=
  match event with
  | none => { state with older := none, latest := none }
  | some cue =>
      ⟨state.latest, some cue,
        confirm state.long state.older cue.1,
        confirm state.short state.latest cue.1⟩

private def older (row : Fin 4) : Cue := ⟨row.val / 2, by omega⟩
private def latest (row : Fin 4) : Cue := ⟨2 + row.val % 2, by omega⟩
private def successor (row : Fin 4) : Cue := ⟨4 + row.val, by omega⟩
private def observe (cue : Cue) : Event := some (cue, 0)
private def context (row : Fin 4) : List Event := [observe (older row), observe (latest row)]
private def episode (row : Fin 4) : List Event := context row ++ [observe (successor row)]

private def training : List Event :=
  (List.finRange 4).flatMap (fun row => episode row ++ [none])

private def warm : Tissue := training.foldl step cold

private def candidates (state : Tissue) : List Cue :=
  match state.older, state.latest with
  | some (old, oldOffset), some (current, currentOffset) =>
    if (oldOffset - currentOffset).natAbs ≤ 75 then
      (List.finRange 8).filter (fun target => state.long old target && state.short current target)
    else []
  | _, _ => []

private def code (cue : Cue) : ℕ := 4 * (cue.val - 3)

private def prediction (state : Tissue) : ℕ :=
  match candidates state with
  | [cue] => code cue
  | _ => 0

/-- Jede Zielzelle speichert die beiden angekommenen Quellkoordinaten
unabhängig. Nach der beobachteten Lernfolge stimmen alle vier
eindeutigen Zielkandidaten mit den jeweiligen Folgen überein. -/
theorem four_contextual_predictions_exact (row : Fin 4) :
    prediction ((context row).foldl step warm) = code (successor row) := by
  fin_cases row <;> decide

/-- Jeder der beiden einzeln präsentierten Reize lässt die Ausgabe stumm. -/
theorem context_ablations_silent (row : Fin 4) :
    prediction (step warm (observe (older row))) = 0 ∧
    prediction (step warm (observe (latest row))) = 0 := by
  fin_cases row <;> decide

/-- Die Auswertung misst die vier Folgereize auf einer festen Skala.
Die ersten vier Reizwerte liegen zwischen null und eins. -/
noncomputable abbrev contextualSystem : System Event where
  State := Tissue
  initial := warm
  advance := step
  reading := fun
    | none => 0
    | some (cue, _) => if cue.val < 4 then (cue.val : ℝ) / 4 else (code cue : ℝ)
  respond := fun state event => (prediction (step state event) : ℝ)
  memory := fun state index =>
    if h : index / 8 < 8 then
      if state.long ⟨index / 8, h⟩ ⟨index % 8, by omega⟩ then 1 else 0
    else 0
  readout := fun state => (prediction state : ℝ)

private theorem episode_witness {Obs : Type} (system : System Obs) {a b c : Obs}
    {testedA testedB : Obs}
    (hstart : |system.readout system.initial - system.reading a| ≤ 1)
    (hfirst : |system.readout (system.run [a]) - system.reading b| ≤ 1)
    (hsecond : system.readout (system.run [a, b]) = system.reading c)
    (hne : testedA ≠ testedB) (hsep : system.Separates testedA testedB 4) :
    ∃ witness : G4Witness system 1 4, witness.env = [a, b, c] := by
  refine ⟨⟨[a, b, c], by simp, ?_, testedA, testedB, hne, hsep⟩, rfl⟩
  intro pre next rest eq
  rcases pre with _ | ⟨p, _ | ⟨q, _ | ⟨r, tail⟩⟩⟩
  · have h : a = next := (List.cons.inj eq).1
    subst next
    simpa using hstart
  · have h : b = next := (List.cons.inj (List.cons.inj eq).2).1
    subst next
    have hp : a = p := (List.cons.inj eq).1
    subst p
    exact hfirst
  · obtain ⟨hp, ht⟩ := List.cons.inj eq
    obtain ⟨hq, hu⟩ := List.cons.inj ht
    have hc : c = next := (List.cons.inj hu).1
    subst p q next
    rw [hsecond, sub_self, abs_zero]
    norm_num
  · simp only [List.cons_append, List.cons.injEq] at eq
    rcases eq with ⟨_, _, _, htail⟩
    simp at htail

private theorem input_reading_lt_one {cue : Cue} (h : cue.val < 4) :
    |contextualSystem.reading (observe cue)| ≤ 1 := by
  change |(if cue.val < 4 then (cue.val : ℝ) / 4 else (code cue : ℝ))| ≤ 1
  rw [ite_eq_left h, abs_of_nonneg (by positivity)]
  have bound : (cue.val : ℝ) < 4 := by exact_mod_cast h
  linarith

private def cueA : Event := observe 2
private def cueB : Event := observe 3
private def shiftedCue : Event := some (2, 75)
private def contextPrefix : List Event := [observe 0]
private def stateBeforeCue : Tissue := contextPrefix.foldl step warm

private theorem respond_a : contextualSystem.respond (contextualSystem.run contextPrefix) cueA = 4 := by
  have h : prediction (step stateBeforeCue cueA) = 4 := by decide
  change (prediction (step stateBeforeCue cueA) : ℝ) = 4
  exact_mod_cast h

private theorem respond_b : contextualSystem.respond (contextualSystem.run contextPrefix) cueB = 8 := by
  have h : prediction (step stateBeforeCue cueB) = 8 := by decide
  change (prediction (step stateBeforeCue cueB) : ℝ) = 8
  exact_mod_cast h

private theorem learned_cues_separated : contextualSystem.Separates cueA cueB 4 := by
  refine ⟨contextualSystem.run contextPrefix, contextualSystem.reachable_run contextPrefix, ?_⟩
  rw [respond_a, respond_b]
  norm_num

/-- Zu jeder der vier Folgen gibt es einen G4-Zeugen mit Fehlertoleranz eins
an den kurzen Präfixen und exakter Vorhersage nach den beiden Kontextreizen.
Der Startzustand entsteht durch lokale Updates aus `cold`. -/
theorem g4_after_local_context_learning (row : Fin 4) :
    (∃ witness : G4Witness contextualSystem 1 4, witness.env = episode row) ∧
      contextualSystem.readout (contextualSystem.run (context row)) =
        contextualSystem.reading (observe (successor row)) := by
  have hn : ¬ (successor row).val < 4 := by simp [successor]
  have htarget :
      contextualSystem.readout (contextualSystem.run (context row)) =
        contextualSystem.reading (observe (successor row)) := by
    change (prediction ((context row).foldl step warm) : ℝ) =
      if (successor row).val < 4 then ((successor row).val : ℝ) / 4 else
        (code (successor row) : ℝ)
    rw [ite_eq_right hn, four_contextual_predictions_exact]
  refine ⟨episode_witness contextualSystem ?_ ?_ htarget
    (show cueA ≠ cueB by decide) learned_cues_separated, htarget⟩
  · have hw : prediction warm = 0 := by decide
    change |(prediction warm : ℝ) - contextualSystem.reading (observe (older row))| ≤ 1
    rw [hw, Nat.cast_zero, zero_sub, abs_neg]
    apply input_reading_lt_one
    simp [older]
    omega
  · have hfirst := (context_ablations_silent row).1
    change |(prediction (step warm (observe (older row))) : ℝ) -
        contextualSystem.reading (observe (latest row))| ≤ 1
    rw [hfirst, Nat.cast_zero, zero_sub, abs_neg]
    apply input_reading_lt_one
    simp [latest]
    omega

/-- Dasselbe gelernte System erfüllt G4 und G6. Eine ungezeigte
Verschiebung der jüngeren Eingabe hält die Vorhersage im selben
erreichbaren Kontextzustand exakt bei ihrem gespeicherten Wert. -/
theorem joint_context_prediction_generalization :
    G4 contextualSystem 1 4 ∧ G6 contextualSystem 4 := by
  obtain ⟨witness, _⟩ := (g4_after_local_context_learning 0).1
  refine ⟨⟨by norm_num, by norm_num, ⟨witness⟩⟩, by norm_num, ⟨⟨training, cueA, cueB,
    shiftedCue, by decide, by decide, by decide, by decide, learned_cues_separated, ?_⟩⟩⟩
  refine ⟨contextualSystem.run contextPrefix, contextualSystem.reachable_run contextPrefix, ?_⟩
  have h : prediction (step stateBeforeCue shiftedCue) = 4 := by decide
  have response : contextualSystem.respond (contextualSystem.run contextPrefix) shiftedCue = 4 := by
    change (prediction (step stateBeforeCue shiftedCue) : ℝ) = 4
    exact_mod_cast h
  rw [response, respond_a, respond_b]
  norm_num

end Research.RecruitedContextPrediction
