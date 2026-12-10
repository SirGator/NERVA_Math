import Research.Model.RecruitedNetwork
import Knowledge.ArtificialIntelligence.PredictiveStates

/-! # Getrennte Auswertung für zwei disjunkte Lernreize -/

namespace Research.RecruitedNetwork

def singleton (i : Fin n) : Signal n := fun j => decide (j = i)

def pairInput (i j : Fin 4) : Signal 4 := fun k => decide (k = i ∨ k = j)

def trainingPairs : List (Signal 4) := [pairInput 0 1, pairInput 2 3]

def identitySeed : Seed := ⟨Equiv.refl _, Equiv.refl _⟩

private theorem initial_singleton_hidden_silent (seed : Seed) (i : Fin 4) (rule : MatchRule) :
    hiddenActivityWith rule seed initial (singleton i) = fun _ => false := by
  have hco : coincidence (singleton i) = false := by
    apply decide_eq_false
    rintro ⟨a, b, hab, ha, hb⟩
    exact hab ((of_decide_eq_true ha).trans (of_decide_eq_true hb).symm)
  funext j
  cases rule <;> simp [hiddenActivityWith, hco, activity, drive, Recognizes, initial, Matches]

theorem initial_singleton_silent (seed : Seed) (i : Fin 4) (rule : MatchRule := .overlap) :
    readoutWith rule seed initial (singleton i) = fun _ => false := by
  unfold readoutWith
  rw [initial_singleton_hidden_silent seed i rule]
  funext k
  simp [activity, drive, Recognizes, initial, Matches]

private theorem step_initial_singleton (seed : Seed) (i : Fin 4) (rule : MatchRule) :
    stepWith rule seed initial (singleton i) = initial := by
  unfold stepWith
  rw [initial_singleton_silent seed i rule, initial_singleton_hidden_silent seed i rule]
  simp [initial]
  constructor <;> funext j k <;> simp [update]

/-- Getrennte Präsentation derselben Sinnesreize entfernt die Koinzidenz.
Beliebige Reihenfolgen von Einzelreizen bilden aus der leeren Initialisierung
keine Verbindungen. -/
theorem split_singletons_control (seed : Seed) (xs : List (Fin 4)) (rule : MatchRule := .overlap) :
    runWith rule seed (xs.map singleton) = initial := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (xs.map singleton).foldl (stepWith rule seed) (stepWith rule seed initial (singleton i)) = initial
    rw [step_initial_singleton seed i rule]
    exact ih

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- Beide Reizpaare erhalten eigene Verarbeitungszellen. Jeder der vier
Einzelreize aktiviert nach der Lernfolge die Zelle seines Paars. -/
theorem disjoint_pair_hidden_recall (i : Fin 4) :
    hiddenActivity identitySeed (run identitySeed trainingPairs) (singleton i) =
      singleton (if i.val < 2 then 7 else 6) := by
  funext j
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
/-- Der native Ausgang erkennt jedes der beiden gelernten Paare auch bei
einem unvollständigen Reiz. -/
theorem disjoint_pair_output_recall (i : Fin 4) :
    readout identitySeed (run identitySeed trainingPairs) (singleton i) =
      singleton (if i.val < 2 then 3 else 2) := by
  funext j
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- Die zuerst erworbene Zuordnung ist vor und nach Erwerb des zweiten Paars
am selben nativen Ausgang abrufbar. -/
theorem first_pair_recall_before_second :
    readout identitySeed (run identitySeed [pairInput 0 1]) (singleton 0) = singleton 3 := by
  funext j
  fin_cases j <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
/-- Beim Tausch der Erwerbsreihenfolge tauscht der erste Reiz auch den
nativen Ausgang, obwohl Topologie und Initialisierung dieselben bleiben. -/
theorem reversed_order_recall :
    readout identitySeed (run identitySeed [pairInput 2 3, pairInput 0 1]) (singleton 0) = singleton 2 := by
  funext j
  fin_cases j <;> decide

theorem identity_reindex (seed : Seed) :
    identitySeed.reindex seed.hidden seed.output = seed := by cases seed; rfl

theorem singleton_reindex (p : Equiv.Perm (Fin n)) (k : Fin n) :
    (fun i => singleton k (p i)) = singleton (p.symm k) := by
  funext i
  simp only [singleton]
  congr 1
  apply propext
  constructor
  · intro h
    simpa using congrArg p.symm h
  · intro h
    simp [h]

/-- Die Zuordnung zu den Ausgängen folgt der Initialisierung und der Erfahrung
für jede Permutation der Zellprioritäten. -/
theorem disjoint_pair_output_recall_all_seeds (seed : Seed) (i : Fin 4) :
    readout seed (run seed trainingPairs) (singleton i) =
      singleton (seed.output.symm (if i.val < 2 then 3 else 2)) := by
  calc
    _ = readout (identitySeed.reindex seed.hidden seed.output)
        ((run identitySeed trainingPairs).reindex seed.hidden seed.output)
        (singleton i) := by rw [← run_reindex, identity_reindex]
    _ = _ := by
      rw [readout, readout_reindex, ← readout, disjoint_pair_output_recall, singleton_reindex]

theorem disjoint_pair_hidden_recall_all_seeds (seed : Seed) (i : Fin 4) :
    hiddenActivity seed (run seed trainingPairs) (singleton i) =
      singleton (seed.hidden.symm (if i.val < 2 then 7 else 6)) := by
  calc
    _ = hiddenActivity (identitySeed.reindex seed.hidden seed.output)
        ((run identitySeed trainingPairs).reindex seed.hidden seed.output)
        (singleton i) := by rw [← run_reindex, identity_reindex]
    _ = _ := by
      rw [hiddenActivity, hiddenActivity_reindex, ← hiddenActivity, disjoint_pair_hidden_recall,
        singleton_reindex]

private theorem singleton_injective : Function.Injective (@singleton n) := by
  intro i j h
  by_contra hne
  have h' := congrFun h i
  simp [singleton, hne] at h'

/-- Externe Verteilung des nächsten Gruppensymbols in der vor dem Lauf
festgelegten Testumwelt. Sie ist kein Eingang von `step`. -/
def pairFuture (i : Fin 4) (future : Bool) : ℝ :=
  if future = decide (i.val < 2) then 1 else 0

open Knowledge.ArtificialIntelligence.PredictiveStates

private theorem pairFuture_eq_iff (i j : Fin 4) :
    PredictivelyEqual pairFuture i j ↔ (i.val < 2 ↔ j.val < 2) := by
  constructor
  · intro h
    have ht := h true
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;>
      simp [pairFuture, hi, hj] at ht ⊢
  · intro h future
    simp only [pairFuture, h]

/-- Für die festgelegte Testumwelt trennt der native Ausgang genau die zwei
unterschiedlichen Vorhersageklassen und vereinigt äquivalente Teilreize. -/
theorem native_readout_exact_predictive_partition (seed : Seed) :
    MinimalPredictivePartitionTarget pairFuture
      (fun i => readout seed (run seed trainingPairs) (singleton i)) := by
  have hout (i j : Fin 4) :
      readout seed (run seed trainingPairs) (singleton i) =
        readout seed (run seed trainingPairs) (singleton j) ↔
          (i.val < 2 ↔ j.val < 2) := by
    rw [disjoint_pair_output_recall_all_seeds, disjoint_pair_output_recall_all_seeds,
      singleton_injective.eq_iff, seed.output.symm.injective.eq_iff]
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;> simp [hi, hj]
  exact ⟨fun i j h => (pairFuture_eq_iff i j).mpr ((hout i j).mp h),
    fun i j h => (hout i j).mpr ((pairFuture_eq_iff i j).mp h)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem pair_replay_support (x : Signal 4) (hx : x ∈ trainingPairs) :
    SameSupport (step identitySeed (run identitySeed trainingPairs) x)
      (run identitySeed trainingPairs) := by
  simp [trainingPairs] at hx
  rcases hx with rfl | rfl <;> constructor <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> decide

private theorem replay_support (st : State) (xs : List (Signal 4))
    (hs : SameSupport st (run identitySeed trainingPairs))
    (hx : ∀ x ∈ xs, x ∈ trainingPairs) :
    SameSupport (xs.foldl (step identitySeed) st) (run identitySeed trainingPairs) := by
  induction xs generalizing st with
  | nil => exact hs
  | cons x xs ih =>
    apply ih
    · have hstep := step_sameSupport identitySeed x hs
      have hclosed := pair_replay_support x (hx x (List.mem_cons_self))
      exact ⟨fun i j => (hstep.1 i j).trans (hclosed.1 i j),
        fun i j => (hstep.2 i j).trans (hclosed.2 i j)⟩
    · exact fun x hmem => hx x (List.mem_cons_of_mem _ hmem)

/-- Beliebig viele Wiederholungen der erworbenen Reizpaare erhalten die native
Ausgabe für jeden anschließenden Reiz und für alle Permutationsseeds. -/
theorem repeated_pairs_preserve_readout (seed : Seed) (xs : List (Signal 4))
    (hx : ∀ x ∈ xs, x ∈ trainingPairs) (query : Signal 4) :
    readout seed (run seed (trainingPairs ++ xs)) query =
      readout seed (run seed trainingPairs) query := by
  have hs : SameSupport (run identitySeed (trainingPairs ++ xs)) (run identitySeed trainingPairs) := by
    unfold run runWith
    rw [List.foldl_append]
    exact replay_support _ _ ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩ hx
  have hr (input : List (Signal 4)) :
      readout seed (run seed input) query =
        fun j => readout identitySeed (run identitySeed input) query (seed.output j) := by
    conv_lhs => rw [run, readout, ← identity_reindex seed, run_reindex, readout_reindex]
  rw [hr (trainingPairs ++ xs), hr trainingPairs]
  exact congrArg (fun signal => fun j => signal (seed.output j))
    (readout_sameSupport identitySeed query hs)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- Ein neuer überlappender Reiz kann den Abruf umlenken, selbst wenn alle
vorhandenen Synapsen erhalten bleiben. Eingang 2 wechselt von Ausgang 2 auf 3. -/
theorem overlap_alters_readout :
    readout identitySeed (run identitySeed trainingPairs) (singleton 2) ≠
      readout identitySeed (run identitySeed (trainingPairs ++ [pairInput 0 2])) (singleton 2) := by
  intro h
  have at_old_output := congrFun h (2 : Fin 4)
  have old_value : readout identitySeed (run identitySeed trainingPairs) (singleton 2) 2 = true := by
    decide
  have new_value :
      readout identitySeed (run identitySeed (trainingPairs ++ [pairInput 0 2])) (singleton 2) 2 = false := by
    decide
  rw [old_value, new_value] at at_old_output
  cases at_old_output

end Research.RecruitedNetwork
