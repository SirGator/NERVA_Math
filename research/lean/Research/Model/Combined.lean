import Research.Model.PoolProjection
import NERVA.Dynamics.Membrane
import NERVA.Learning.Homeostasis
import NERVA.Learning.STDP
import NERVA.Learning.WeightUpdate

/-! # Gemeinsamer Lernschritt einer Zelle und ihres eingehenden Pools

Reelle Projektion des Pair-STDP-Pfads mit direkter Publikation auf das
Intervall `[0, 2]`, konstanter intrinsischer Treibung zwischen Zeitstapeln
und ohne zusätzliche Burst-, Rebound- oder Adaptationsverstärkung. Der
Zeitstapel liefert signierte Ankunftsamplituden, lokale Paargelegenheiten,
gegebenenfalls einen anstehenden Wettbewerb und lokale Wartungsmessungen.
-/

namespace Research.Combined

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

structure State (I : Type*) where
  neuron : NERVA.NeuronState
  time : NERVA.SimTime
  weight : I → ℝ
  intrinsic : ℝ
  structural : ℝ

/-- Eine lokale Paargelegenheit. Ein Partner außerhalb des Fensters wird
wie ein fehlender Partner übergeben. Die Amplitude ist für LTD negativ. -/
structure Pair (I : Type*) where
  synapse : I
  ageUs : Option ℕ
  windowUs : ℝ
  tauUs : ℝ
  amplitude : ℝ
  correction : ℝ

def Pair.pressure (p : Pair I) : ℝ :=
  let kernel := p.ageUs.elim 0 fun age => NERVA.maskedKernelReal age p.windowUs p.tauUs
  p.amplitude * (kernel - p.correction)

structure Maintenance where
  firingAvg : ℝ
  inputAvg : ℝ
  elapsedSeconds : ℝ

/-- Eingaben eines Zeitstapels für eine betroffene Zelle. `post` enthält die
Paargelegenheiten für den Fall, dass sie in diesem Zeitstapel feuert. -/
structure Batch (I : Type*) where
  time : NERVA.SimTime
  arrivals : List ℝ
  pre : List (Pair I)
  post : List (Pair I)
  competition : Option {b : ℝ // 0 ≤ b}
  maintenance : Option Maintenance

/-- Mehrere gleich starke Ankünfte tragen einzeln zur Integration bei. -/
def Batch.input (b : Batch I) : ℝ := b.arrivals.sum

omit [Fintype I] [DecidableEq I] in
theorem Batch.input_eq_of_perm (b c : Batch I) (h : b.arrivals.Perm c.arrivals) :
    b.input = c.input := h.sum_eq

def applyPairs (w : I → ℝ) (pairs : List (Pair I)) : I → ℝ :=
  pairs.foldl (fun weights p => Function.update weights p.synapse
    (NERVA.softUpdate NERVA.WeightBounds.competition (weights p.synapse) p.pressure)) w

private def integrate (p : NERVA.LifParams) (st : State I) (b : Batch I) :
    NERVA.NeuronState × Bool := by
  classical
  let v := NERVA.lifAdvance p st.intrinsic st.neuron.potential (b.time - st.time)
  let cell := { st.neuron with potential := v }
  exact if NERVA.isRefractory cell b.time then (cell, false)
    else if NERVA.willFire p cell b.time b.input then (NERVA.applySpike p cell b.time, true)
    else ({ cell with potential := v + b.input }, false)

def applyCompetition (w : I → ℝ) (pending : Option {b : ℝ // 0 ≤ b}) : I → ℝ :=
  match pending with
  | none => w
  | some budget => PoolProjection.normalize w budget.val budget.property

private def maintain (p : NERVA.HomeostasisParams) (st : State I) : Option Maintenance → State I
  | none => st
  | some m => { st with
      intrinsic := NERVA.maintainIntrinsic p st.intrinsic m.firingAvg m.inputAvg m.elapsedSeconds
      structural := NERVA.maintainStructural p st.structural m.inputAvg m.elapsedSeconds }

/-- Prä-Paare, Integration der Ankünfte, Post-Paare bei einem Spike,
Poolprojektion und anschließend lokale Wartung. -/
def step (lif : NERVA.LifParams) (homeostasis : NERVA.HomeostasisParams)
    (st : State I) (b : Batch I) : State I × Bool :=
  let preWeights := applyPairs st.weight b.pre
  let (neuron, spiked) := integrate lif st b
  let learned := if spiked then applyPairs preWeights b.post else preWeights
  let projected := applyCompetition learned b.competition
  (maintain homeostasis { st with neuron, time := b.time, weight := projected } b.maintenance, spiked)

def InBounds (p : NERVA.HomeostasisParams) (st : State I) : Prop :=
  (∀ i, st.weight i ∈ Set.Icc 0 2) ∧
  st.intrinsic ∈ Set.Icc p.minIntrinsic p.maxIntrinsic ∧
  st.structural ∈ Set.Icc p.minStructural p.maxStructural

private theorem applyPairs_mem (w : I → ℝ) (pairs : List (Pair I))
    (hw : ∀ i, w i ∈ Set.Icc 0 2) : ∀ i, applyPairs w pairs i ∈ Set.Icc 0 2 := by
  induction pairs generalizing w with
  | nil => exact hw
  | cons p tail ih =>
    apply ih
    intro i
    by_cases h : i = p.synapse
    · subst i
      dsimp only
      rw [Function.update_self]
      exact NERVA.softUpdate_mem NERVA.WeightBounds.competition
        (w p.synapse) p.pressure (hw p.synapse)
    · simpa only [Function.update_of_ne h] using hw i

omit [Fintype I] [DecidableEq I] in
private theorem maintain_inBounds (p : NERVA.HomeostasisParams) (st : State I)
    (m : Option Maintenance) (h : InBounds p st) : InBounds p (maintain p st m) := by
  cases m with
  | none => exact h
  | some m => exact ⟨h.1,
      NERVA.maintainIntrinsic_mem p st.intrinsic m.firingAvg m.inputAvg m.elapsedSeconds,
      NERVA.maintainStructural_mem p st.structural m.inputAvg m.elapsedSeconds⟩

/-- Die Gewichts-, Strom- und Strukturgrenzen sind im kombinierten Schritt invariant. -/
theorem step_inBounds (lif : NERVA.LifParams) (p : NERVA.HomeostasisParams)
    (st : State I) (b : Batch I) (h : InBounds p st) : InBounds p (step lif p st b).1 := by
  have hpre := applyPairs_mem st.weight b.pre h.1
  have hlearn : ∀ i,
      (if (integrate lif st b).2 then applyPairs (applyPairs st.weight b.pre) b.post
        else applyPairs st.weight b.pre) i ∈ Set.Icc 0 2 := by
    split
    · exact applyPairs_mem _ _ hpre
    · exact hpre
  have hproject : ∀ i,
      applyCompetition
        (if (integrate lif st b).2 then applyPairs (applyPairs st.weight b.pre) b.post
          else applyPairs st.weight b.pre) b.competition i ∈ Set.Icc 0 2 := by
    cases b.competition with
    | none => exact hlearn
    | some budget => exact PoolProjection.normalize_mem _ _ budget.property
  cases hcell : integrate lif st b with
  | mk cell spiked =>
    simpa only [step, hcell] using
      (maintain_inBounds p
        { st with neuron := cell, time := b.time, weight := _ } b.maintenance
        ⟨by simpa only [hcell, Prod.snd] using hproject, h.2⟩)

/-- Erreichbare Zustände bleiben auch unter beliebig vielen Zeitstapeln in diesen Grenzen. -/
theorem sequence_inBounds (lif : NERVA.LifParams) (p : NERVA.HomeostasisParams)
    (st : State I) (batches : List (Batch I)) (h : InBounds p st) :
    InBounds p (batches.foldl (fun state batch => (step lif p state batch).1) st) := by
  induction batches generalizing st with
  | nil => exact h
  | cons batch rest ih => exact ih _ (step_inBounds lif p st batch h)

/-- Lokale Wartung kommt nach der Spike-Entscheidung desselben Zeitstapels. -/
theorem spike_independent_of_current_maintenance (lif : NERVA.LifParams) (p : NERVA.HomeostasisParams)
    (st : State I) (b : Batch I) (m : Option Maintenance) :
    (step lif p st { b with maintenance := m }).2 = (step lif p st b).2 := rfl

/-- Hält man die Poolprojektion fest, kann ein positiver Paarbeitrag an der
ersten Synapse die zweite schwächen, an der kein Paarbeitrag anliegt. -/
theorem single_pair_competition_interference {a b requested : ℝ} (ha : 0 < a) (haMax : a < 2)
    (hb : 0 < b) (hbudget : 0 < requested) (hcap : requested ≤ 2)
    (p : Pair Bool) (hsyn : p.synapse = true) (hpressure : 0 < p.pressure) :
    applyCompetition (applyPairs (PoolProjection.pairWeights a b) [p]) (some ⟨requested, hbudget.le⟩)
        false <
      applyCompetition (PoolProjection.pairWeights a b) (some ⟨requested, hbudget.le⟩) false := by
  let a' := NERVA.softUpdate NERVA.WeightBounds.competition a p.pressure
  have haup : a < a' := by
    have h := NERVA.softUpdate_strict_up NERVA.WeightBounds.competition haMax le_rfl hpressure
    rw [NERVA.softUpdate_zero NERVA.WeightBounds.competition a ⟨ha.le, haMax.le⟩] at h
    exact h
  have heq : applyPairs (PoolProjection.pairWeights a b) [p] = PoolProjection.pairWeights a' b := by
    funext i
    cases i <;> simp [applyPairs, hsyn, PoolProjection.pairWeights, a']
  rw [heq]
  exact PoolProjection.competition_weakens_other_synapse ha haup hb hbudget hcap

end
end Research.Combined
