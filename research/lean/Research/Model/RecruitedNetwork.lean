import Mathlib

/-! # Lokale Rekrutierung und nativer Abruf im 4×8×4-Modell

Das Modell betrachtet diskrete Reiz- und Lernereignisse. Potenzielle
Afferenzen liefern lokale Prä-Spuren. Bei Koinzidenz mit postsynaptischer
Aktivität nimmt die ganzzahlige Gewichtsmagnitude bis zur Kapazität zu.
Seitliche Hemmung im jeweiligen Zellpool lässt nur einen strikt stärksten
Kandidaten feuern. Die Initialisierung enthält keine gebildeten Synapsen.
-/

namespace Research.RecruitedNetwork

abbrev Signal (n : ℕ) := Fin n → Bool
abbrev Synapses (src dst : ℕ) := Fin dst → Fin src → ℕ

/-- Eine positive Koinzidenz an einer bereits gebildeten Afferenz. -/
def Matches (w : Synapses src dst) (input : Signal src) (i : Fin dst) : Prop :=
  ∃ j : Fin src, 0 < w i j ∧ input j = true

instance (w : Synapses src dst) (input : Signal src) (i : Fin dst) :
    Decidable (Matches w input i) := by unfold Matches; infer_instance

/-- Ein Zielneuron mit ausschließlich stummen Afferenzen ist rekrutierbar. -/
def Vacant (w : Synapses src dst) (i : Fin dst) : Prop := ∀ j, ¬ 0 < w i j

instance (w : Synapses src dst) (i : Fin dst) : Decidable (Vacant w i) := by
  unfold Vacant
  infer_instance

inductive MatchRule where
  | overlap
  | covered

/-- Der zweite Fall lässt einen bestehenden Reizpfad nur dann feuern, wenn
alle momentan aktiven Afferenzen bereits positive Gewichte besitzen. -/
def Recognizes (rule : MatchRule) (w : Synapses src dst) (input : Signal src) (i : Fin dst) : Prop :=
  match rule with
  | .overlap => Matches w input i
  | .covered => Matches w input i ∧ ∀ j : Fin src, input j = true → 0 < w i j

instance (rule : MatchRule) (w : Synapses src dst) (input : Signal src) (i : Fin dst) :
    Decidable (Recognizes rule w input i) := by cases rule <;> unfold Recognizes <;> infer_instance

/-- Ein passender bestehender Engrammträger hat Vorrang. Die feste Rangfolge
ist eigenschaftslos bezüglich der Eingänge und bricht Gleichstände im Pool. -/
def drive (rank : Equiv.Perm (Fin dst)) (w : Synapses src dst) (input : Signal src)
    (recruit : Bool) (i : Fin dst) (rule : MatchRule := .overlap) : ℕ :=
  if Recognizes rule w input i then dst + (rank i).val + 1
  else if recruit = true ∧ Vacant w i then (rank i).val + 1 else 0

/-- Hemmung durch alle anderen Zellen des lokalen Pools. -/
def activity (rank : Equiv.Perm (Fin dst)) (w : Synapses src dst) (input : Signal src)
    (recruit : Bool) (rule : MatchRule := .overlap) : Signal dst := fun i =>
  decide (0 < drive rank w input recruit i rule ∧
    ∀ j : Fin dst, j ≠ i → drive rank w input recruit j rule < drive rank w input recruit i rule)

/-- Ein lokaler Plastizitäts- und Wachstumsschritt an einer einzelnen Afferenz. -/
def update (w : Synapses src dst) (pre : Signal src) (post : Signal dst) : Synapses src dst :=
  fun i j => w i j + if pre j && post i then min 1 (2 - w i j) else 0

theorem update_ge (w : Synapses src dst) (pre : Signal src) (post : Signal dst)
    (i : Fin dst) (j : Fin src) : w i j ≤ update w pre post i j :=
  Nat.le_add_right _ _

theorem update_le_two {w : Synapses src dst} {i : Fin dst} {j : Fin src}
    (h : w i j ≤ 2) (pre : Signal src) (post : Signal dst) : update w pre post i j ≤ 2 := by
  unfold update
  split <;> omega

/-- Neue Verarbeitungszellen benötigen eine sensorische Koinzidenz.
Einzelne Signale können bereits gebildete Verbindungen reaktivieren. -/
def coincidence (input : Signal 4) : Bool :=
  decide (∃ i j : Fin 4, i ≠ j ∧ input i = true ∧ input j = true)

structure Seed where
  hidden : Equiv.Perm (Fin 8)
  output : Equiv.Perm (Fin 4)

structure State where
  incoming : Synapses 4 8
  outgoing : Synapses 8 4

def initial : State := ⟨fun _ _ => 0, fun _ _ => 0⟩

def hiddenActivityWith (rule : MatchRule) (seed : Seed) (st : State) (input : Signal 4) : Signal 8 :=
  activity seed.hidden st.incoming input (coincidence input) rule

abbrev hiddenActivity := hiddenActivityWith .overlap

def readoutWith (rule : MatchRule) (seed : Seed) (st : State) (input : Signal 4) : Signal 4 :=
  let hidden := hiddenActivityWith rule seed st input
  activity seed.output st.outgoing hidden (decide (∃ i : Fin 8, hidden i = true))

abbrev readout := readoutWith .overlap

/-- Gestalt des gespeicherten Zustands bei der Ausführung. Ein späterer
Schritt liest Werte aus der Tabelle, ohne alte Lernschritte neu auszuwerten. -/
private def weightTable (w : Synapses src dst) : Vector (Vector ℕ src) dst :=
  Vector.ofFn (fun i : Fin dst => Vector.ofFn (w i))

private def readTable (rows : Vector (Vector ℕ src) dst) : Synapses src dst :=
  fun i j => rows[i.val][j.val]

@[simp] private theorem tabulate_eq (w : Synapses src dst) : readTable (weightTable w) = w := by
  funext i j
  simp [readTable, weightTable]

/-- Die Ausgaben des Ereignisses werden aus den Gewichten vor dem Schritt
berechnet. Erst danach schreibt lokale Koinzidenz die neuen Gewichte. -/
def stepWith (rule : MatchRule) (seed : Seed) (st : State) (input : Signal 4) : State :=
  let hidden := hiddenActivityWith rule seed st input
  let incoming := weightTable (update st.incoming input hidden)
  let outgoing := weightTable (update st.outgoing hidden (readoutWith rule seed st input))
  ⟨readTable incoming, readTable outgoing⟩

abbrev step := stepWith .overlap

def runWith (rule : MatchRule) (seed : Seed) (inputs : List (Signal 4)) : State :=
  inputs.foldl (stepWith rule seed) initial

abbrev run := runWith .overlap

def InBounds (st : State) : Prop :=
  (∀ i j, st.incoming i j ≤ 2) ∧ (∀ i j, st.outgoing i j ≤ 2)

theorem run_inBounds (seed : Seed) (inputs : List (Signal 4)) (rule : MatchRule := .overlap) :
    InBounds (runWith rule seed inputs) := by
  have local_step (st : State) (x : Signal 4) (h : InBounds st) : InBounds (stepWith rule seed st x) := by
    simp only [stepWith, InBounds, tabulate_eq]
    exact ⟨fun i j => update_le_two (h.1 i j) _ _, fun i j => update_le_two (h.2 i j) _ _⟩
  have all_steps (st : State) (h : InBounds st) (xs : List (Signal 4)) :
      InBounds (xs.foldl (stepWith rule seed) st) := by
    induction xs generalizing st with
    | nil => exact h
    | cons x xs ih => exact ih _ (local_step st x h)
  exact all_steps initial ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩ inputs

theorem step_preserves_connections (seed : Seed) (st : State) (input : Signal 4)
    (rule : MatchRule := .overlap) :
    (∀ i j, st.incoming i j ≤ (stepWith rule seed st input).incoming i j) ∧
      (∀ i j, st.outgoing i j ≤ (stepWith rule seed st input).outgoing i j) := by
  simp only [stepWith, tabulate_eq]
  exact ⟨fun i j => update_ge _ _ _ i j, fun i j => update_ge _ _ _ i j⟩

/-- Positive Gewichtsstärken dürfen sich unterscheiden, während die gebildeten
Verbindungen und damit die verfügbaren Reizpfade übereinstimmen. -/
def SameSupport (st other : State) : Prop :=
  (∀ i j, 0 < st.incoming i j ↔ 0 < other.incoming i j) ∧
    (∀ i j, 0 < st.outgoing i j ↔ 0 < other.outgoing i j)

private theorem activity_sameSupport (rank : Equiv.Perm (Fin dst)) (w v : Synapses src dst)
    (x : Signal src) (recruit : Bool) (h : ∀ i j, 0 < w i j ↔ 0 < v i j)
    (rule : MatchRule) : activity rank w x recruit rule = activity rank v x recruit rule := by
  have hd (i : Fin dst) : drive rank w x recruit i rule = drive rank v x recruit i rule := by
    have hm : Recognizes rule w x i ↔ Recognizes rule v x i := by
      cases rule <;> simp only [Recognizes, Matches, h]
    have hv : Vacant w i ↔ Vacant v i := by simp only [Vacant, h]
    simp only [drive, hm, hv]
  funext i
  simp only [activity, hd]

theorem readout_sameSupport (seed : Seed) (x : Signal 4) {st other : State}
    (h : SameSupport st other) (rule : MatchRule := .overlap) :
    readoutWith rule seed st x = readoutWith rule seed other x := by
  have hh : hiddenActivityWith rule seed st x = hiddenActivityWith rule seed other x :=
    activity_sameSupport _ _ _ _ _ h.1 rule
  unfold readoutWith
  rw [hh]
  exact activity_sameSupport _ _ _ _ _ h.2 .overlap

private theorem update_pos_iff (w : Synapses src dst) (pre : Signal src) (post : Signal dst)
    (i : Fin dst) (j : Fin src) :
    0 < update w pre post i j ↔ 0 < w i j ∨ (pre j = true ∧ post i = true) := by
  by_cases hw : 0 < w i j
  · simp [hw, hw.trans_le (update_ge w pre post i j)]
  · have hz : w i j = 0 := by omega
    cases hp : pre j <;> cases hq : post i <;> simp [update, hz, hp, hq]

theorem step_sameSupport (seed : Seed) (x : Signal 4) {st other : State}
    (h : SameSupport st other) (rule : MatchRule := .overlap) :
    SameSupport (stepWith rule seed st x) (stepWith rule seed other x) := by
  have hh : hiddenActivityWith rule seed st x = hiddenActivityWith rule seed other x :=
    activity_sameSupport _ _ _ _ _ h.1 rule
  have hr := readout_sameSupport seed x h rule
  constructor
  · intro i j
    simp only [stepWith, tabulate_eq, update_pos_iff, h.1, hh]
  · intro i j
    simp only [stepWith, tabulate_eq, update_pos_iff, h.2, hh, hr]

private theorem activity_unique (rank : Equiv.Perm (Fin dst)) (w : Synapses src dst)
    (x : Signal src) (recruit : Bool) (rule : MatchRule) {i j : Fin dst}
    (hi : activity rank w x recruit rule i = true) (hj : activity rank w x recruit rule j = true) :
    i = j := by
  by_contra h
  have hl := (of_decide_eq_true hi).2 j (Ne.symm h)
  have hr := (of_decide_eq_true hj).2 i h
  exact (not_lt_of_ge hr.le) hl

private theorem active_occupied_recognizes (rank : Equiv.Perm (Fin dst)) (w : Synapses src dst)
    (x : Signal src) (recruit : Bool) (rule : MatchRule) (i : Fin dst)
    (hoccupied : ¬ Vacant w i) (hactive : activity rank w x recruit rule i = true) :
    Recognizes rule w x i := by
  have hp := (of_decide_eq_true hactive).1
  by_contra h
  simp [drive, h, hoccupied] at hp

/-- Bereits gebildete Reizpfade behalten im gedeckten Modus den Träger ihrer
Afferenzen auch bei unbekannten Eingaben. Stärken dürfen weiterlernen. -/
theorem covered_occupied_input_support (seed : Seed) (st : State) (x : Signal 4) (i : Fin 8)
    (hoccupied : ¬ Vacant st.incoming i) (j : Fin 4) :
    0 < (stepWith .covered seed st x).incoming i j ↔ 0 < st.incoming i j := by
  simp only [stepWith, tabulate_eq, update_pos_iff]
  constructor
  · rintro (hold | ⟨hpre, hpost⟩)
    · exact hold
    · exact (active_occupied_recognizes seed.hidden st.incoming x (coincidence x)
        .covered i hoccupied hpost).2 j hpre
  · exact Or.inl

/-- Eine besetzte Ausgangszelle erweitert ihren Träger nicht, denn die
Verarbeitung liefert höchstens eine aktive Afferenz je Reizereignis. -/
theorem occupied_output_support (rule : MatchRule) (seed : Seed) (st : State)
    (x : Signal 4) (i : Fin 4) (hoccupied : ¬ Vacant st.outgoing i) (j : Fin 8) :
    0 < (stepWith rule seed st x).outgoing i j ↔ 0 < st.outgoing i j := by
  simp only [stepWith, tabulate_eq, update_pos_iff]
  constructor
  · rintro (hold | ⟨hpre, hpost⟩)
    · exact hold
    · let hidden := hiddenActivityWith rule seed st x
      have hm : Matches st.outgoing hidden i :=
        active_occupied_recognizes seed.output st.outgoing hidden
          (decide (∃ h : Fin 8, hidden h = true)) .overlap i hoccupied hpost
      obtain ⟨k, hw, hk⟩ := hm
      have heq : k = j := activity_unique seed.hidden st.incoming x (coincidence x) rule hk hpre
      rwa [heq] at hw
  · exact Or.inl

def State.reindex (st : State) (hidden : Equiv.Perm (Fin 8)) (output : Equiv.Perm (Fin 4)) : State :=
  ⟨fun i j => st.incoming (hidden i) j, fun i j => st.outgoing (output i) (hidden j)⟩

def Seed.reindex (seed : Seed) (hidden : Equiv.Perm (Fin 8)) (output : Equiv.Perm (Fin 4)) : Seed :=
  ⟨hidden.trans seed.hidden, output.trans seed.output⟩

private theorem drive_reindex (rank : Equiv.Perm (Fin dst)) (w : Synapses src dst)
    (x : Signal src) (recruit : Bool) (a : Equiv.Perm (Fin src)) (b : Equiv.Perm (Fin dst))
    (i : Fin dst) (rule : MatchRule) :
    drive (b.trans rank) (fun u v => w (b u) (a v)) (fun v => x (a v)) recruit i rule =
      drive rank w x recruit (b i) rule := by
  have hmatch : Matches (fun u v => w (b u) (a v)) (fun v => x (a v)) i ↔ Matches w x (b i) := by
    constructor
    · rintro ⟨j, h⟩
      exact ⟨a j, h⟩
    · rintro ⟨j, h⟩
      exact ⟨a.symm j, by simpa using h⟩
  have hvacant : Vacant (fun u v => w (b u) (a v)) i ↔ Vacant w (b i) := by
    constructor
    · intro h j
      simpa using h (a.symm j)
    · exact fun h j => h (a j)
  have hcovered : (∀ j, x (a j) = true → 0 < w (b i) (a j)) ↔
      ∀ j, x j = true → 0 < w (b i) j := by
    constructor
    · intro h j hj
      have h' := h (a.symm j)
      simpa using h' (by simpa using hj)
    · exact fun h j => h (a j)
  cases rule <;> simp only [drive, Recognizes, hmatch, hvacant, hcovered, Equiv.trans_apply]

private theorem activity_reindex (rank : Equiv.Perm (Fin dst)) (w : Synapses src dst)
    (x : Signal src) (recruit : Bool) (a : Equiv.Perm (Fin src)) (b : Equiv.Perm (Fin dst))
    (rule : MatchRule) :
    activity (b.trans rank) (fun u v => w (b u) (a v)) (fun v => x (a v)) recruit rule =
      fun i => activity rank w x recruit rule (b i) := by
  funext i
  simp only [activity, drive_reindex]
  congr 1
  apply propext
  constructor
  · intro h
    refine ⟨h.1, fun j hj => ?_⟩
    have hne : b.symm j ≠ i := fun e => hj (by rw [← e, Equiv.apply_symm_apply])
    simpa using h.2 (b.symm j) hne
  · intro h
    refine ⟨h.1, fun j hj => ?_⟩
    exact h.2 (b j) (fun e => hj (b.injective e))

theorem hiddenActivity_reindex (seed : Seed) (st : State) (x : Signal 4)
    (hidden : Equiv.Perm (Fin 8)) (output : Equiv.Perm (Fin 4))
    (rule : MatchRule := .overlap) :
    hiddenActivityWith rule (seed.reindex hidden output) (st.reindex hidden output) x =
      fun i => hiddenActivityWith rule seed st x (hidden i) :=
  activity_reindex seed.hidden st.incoming x _ (Equiv.refl _) hidden rule

theorem readout_reindex (seed : Seed) (st : State) (x : Signal 4)
    (hidden : Equiv.Perm (Fin 8)) (output : Equiv.Perm (Fin 4)) (rule : MatchRule := .overlap) :
    readoutWith rule (seed.reindex hidden output) (st.reindex hidden output) x =
      fun i => readoutWith rule seed st x (output i) := by
  unfold readoutWith
  rw [hiddenActivity_reindex seed st x hidden output rule]
  have hex : (∃ i : Fin 8, hiddenActivityWith rule seed st x (hidden i) = true) ↔
      ∃ i : Fin 8, hiddenActivityWith rule seed st x i = true := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨hidden i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨hidden.symm i, by simpa using hi⟩
  simp only [hex]
  exact activity_reindex seed.output st.outgoing (hiddenActivityWith rule seed st x) _ hidden output .overlap

/-- Umbenennung der Zellen und ihrer lokalen Prioritäten kommutiert mit einem Lernschritt. -/
theorem step_reindex (seed : Seed) (st : State) (x : Signal 4)
    (hidden : Equiv.Perm (Fin 8)) (output : Equiv.Perm (Fin 4)) (rule : MatchRule := .overlap) :
    stepWith rule (seed.reindex hidden output) (st.reindex hidden output) x =
      (stepWith rule seed st x).reindex hidden output := by
  unfold stepWith
  rw [readout_reindex seed st x hidden output rule, hiddenActivity_reindex seed st x hidden output rule]
  simp only [tabulate_eq]
  rfl

/-- Dasselbe gilt für jede vollständige Lernfolge von der leeren Initialisierung an. -/
theorem run_reindex (seed : Seed) (xs : List (Signal 4))
    (hidden : Equiv.Perm (Fin 8)) (output : Equiv.Perm (Fin 4)) (rule : MatchRule := .overlap) :
    runWith rule (seed.reindex hidden output) xs = (runWith rule seed xs).reindex hidden output := by
  have scan (st : State) (xs : List (Signal 4)) :
      xs.foldl (stepWith rule (seed.reindex hidden output)) (st.reindex hidden output) =
        (xs.foldl (stepWith rule seed) st).reindex hidden output := by
    induction xs generalizing st with
    | nil => rfl
    | cons x xs ih => simp only [List.foldl_cons, step_reindex, ih]
  exact scan initial xs

end Research.RecruitedNetwork
