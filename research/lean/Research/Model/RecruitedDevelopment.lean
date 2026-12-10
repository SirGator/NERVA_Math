import NERVA.Learning.Utility
import Research.Model.RecruitedProtection

/-! # Sichtbarkeit und Gewicht im strukturell veränderlichen Netz

Eine stumme vorhandene Afferenz meldet einen Spike für den lokalen Abgleich.
Eine entfernte Afferenz meldet keine Ankunft. Das positive Gewicht allein
bestimmt die lokale Sichtbarkeit daher nicht.
-/

namespace Research.RecruitedNetwork

abbrev Afferents (src dst : ℕ) := Fin dst → Fin src → Bool

def visibleInput (visible : Afferents src dst) (input : Signal src) (i : Fin dst) : Signal src :=
  fun j => input j && visible i j

def visibleDrive (rank : Equiv.Perm (Fin dst)) (w : Synapses src dst)
    (visible : Afferents src dst) (input : Signal src) (recruit : Signal src → Bool)
    (i : Fin dst) (rule : MatchRule) : ℕ :=
  let observed := visibleInput visible input i
  drive rank w observed (recruit observed) i rule

def visibleActivity (rank : Equiv.Perm (Fin dst)) (w : Synapses src dst)
    (visible : Afferents src dst) (input : Signal src) (recruit : Signal src → Bool)
    (rule : MatchRule) : Signal dst := fun i =>
  decide (0 < visibleDrive rank w visible input recruit i rule ∧
    ∀ j : Fin dst, j ≠ i →
      visibleDrive rank w visible input recruit j rule < visibleDrive rank w visible input recruit i rule)

/-- Sobald jede aktive Quelle bei jedem Ziel sichtbar ist, entscheidet
der Pool genau wie im Gewichtsmodell mit vollständigen Ankünften. -/
theorem visible_activity_eq_of_complete (rank : Equiv.Perm (Fin dst)) (w : Synapses src dst)
    (visible : Afferents src dst) (input : Signal src) (recruit : Signal src → Bool)
    (rule : MatchRule) (h : ∀ i j, input j = true → visible i j = true) :
    visibleActivity rank w visible input recruit rule = activity rank w input (recruit input) rule := by
  have seen (i : Fin dst) : visibleInput visible input i = input := by
    funext j
    cases hj : input j with
    | false => simp [visibleInput, hj]
    | true => simp [visibleInput, hj, h i j hj]
  funext i
  simp only [visibleActivity, visibleDrive, seen, activity]

private theorem recognized_singleton_iff (w : Synapses src dst) (i : Fin dst)
    (cue : Fin src) (rule : MatchRule) : Recognizes rule w (singleton cue) i ↔ 0 < w i cue := by
  have hm : Matches w (singleton cue) i ↔ 0 < w i cue := by
    constructor
    · rintro ⟨j, hw, hcue⟩
      have e : j = cue := of_decide_eq_true hcue
      simpa [e] using hw
    · intro hw
      exact ⟨cue, hw, by simp [singleton]⟩
  cases rule with
  | overlap => exact hm
  | covered =>
    exact ⟨fun h => hm.mp h.1, fun h => ⟨hm.mpr h, fun j hj => by
      have e : j = cue := of_decide_eq_true hj
      simpa [e] using h⟩⟩

private theorem seen_singleton (visible : Afferents src dst) (i : Fin dst) (cue : Fin src) :
    visibleInput visible (singleton cue) i =
      if visible i cue = true then singleton cue else fun _ => false := by
  funext j
  by_cases e : j = cue
  · subst j; cases h : visible i cue <;> simp [visibleInput, singleton, h]
  · cases visible i cue <;> simp [visibleInput, singleton, e]

private theorem coincidence_singleton_false (cue : Fin 4) : coincidence (singleton cue) = false := by
  apply decide_eq_false
  rintro ⟨i, j, hne, hi, hj⟩
  have ei : i = cue := of_decide_eq_true hi
  have ej : j = cue := of_decide_eq_true hj
  exact hne (ei.trans ej.symm)

/-- Das Entfernen stummer Eingangsafferenzen ändert die Auswahl der
Verarbeitungsschicht für einen Einzelreiz nicht. Eine freie Zelle benötigt
weiterhin die Ankünfte aus mindestens zwei unterschiedlichen Quellen. -/
theorem visible_hidden_singleton (rank : Equiv.Perm (Fin dst)) (w : Synapses 4 dst)
    (visible : Afferents 4 dst) (cue : Fin 4) (rule : MatchRule)
    (h : ∀ i j, 0 < w i j → visible i j = true) :
    visibleActivity rank w visible (singleton cue) coincidence rule =
      activity rank w (singleton cue) false rule := by
  have single := coincidence_singleton_false cue
  have scores (i : Fin dst) : visibleDrive rank w visible (singleton cue) coincidence i rule =
      drive rank w (singleton cue) false i rule := by
    unfold visibleDrive
    cases hv : visible i cue with
    | true =>
      have seen := seen_singleton visible i cue
      simp only [hv, ite_true] at seen
      simp [seen, single]
    | false =>
      have seen := seen_singleton visible i cue
      simp only [hv, Bool.false_eq_true, ite_false] at seen
      have hn : ¬ Recognizes rule w (singleton cue) i := by
        intro hr
        have he := h i cue ((recognized_singleton_iff w i cue rule).mp hr)
        simp [hv] at he
      have empty : ¬ Recognizes rule w (fun _ => false) i := by
        cases rule <;> simp [Recognizes, Matches]
      rw [seen]
      simp [drive, empty, hn, coincidence]
  funext i
  simp only [visibleActivity, activity, scores]

/-- Für eine Einzelankunft mit mindestens einem gebildeten Treffer bleibt
die Gewinnerzelle bei jeder Sichtbarkeit der stummen Afferenzen gleich.
Das gilt auch an einem Ausgang, der schon bei einer Quelle rekrutiert. -/
theorem visible_singleton_activity_eq_of_match (rank : Equiv.Perm (Fin dst)) (w : Synapses src dst)
    (visible : Afferents src dst) (cue : Fin src) (recruit : Signal src → Bool)
    (rule : MatchRule) (h : ∀ i j, 0 < w i j → visible i j = true)
    (existsMatch : ∃ i, 0 < w i cue) :
    visibleActivity rank w visible (singleton cue) recruit rule =
      activity rank w (singleton cue) (recruit (singleton cue)) rule := by
  let score := fun i => drive rank w (singleton cue) (recruit (singleton cue)) i rule
  let visibleScore := fun i => visibleDrive rank w visible (singleton cue) recruit i rule
  let high := fun i => dst + (rank i).val + 1
  have hit (i) (hi : 0 < w i cue) : visibleScore i = high i ∧ score i = high i := by
    have hs := seen_singleton visible i cue
    have hr := (recognized_singleton_iff w i cue rule).mpr hi
    simp [visibleScore, visibleDrive, hs, h i cue hi, score, high, drive, hr]
  have miss (i) (hi : ¬ 0 < w i cue) : visibleScore i ≤ dst ∧ score i ≤ dst := by
    have hr : ¬ Recognizes rule w (singleton cue) i :=
      fun hre => hi ((recognized_singleton_iff w i cue rule).mp hre)
    have he : ¬ Recognizes rule w (fun _ => false) i := by
      cases rule <;> simp [Recognizes, Matches]
    have hbound := (rank i).isLt
    constructor
    · unfold visibleScore visibleDrive
      rw [seen_singleton]
      cases visible i cue <;> simp [drive, hr, he] <;> split <;> omega
    · simp [score, drive, hr] <;> split <;> omega
  funext i
  change decide (0 < visibleScore i ∧ ∀ j, j ≠ i → visibleScore j < visibleScore i) =
    decide (0 < score i ∧ ∀ j, j ≠ i → score j < score i)
  congr 1
  apply propext
  by_cases hi : 0 < w i cue
  · have hs := hit i hi
    have comp (j : Fin dst) : visibleScore j < visibleScore i ↔ score j < score i := by
      by_cases hj : 0 < w j cue
      · rcases hit j hj with ⟨hl, hr⟩
        rw [hl, hr, hs.1, hs.2]
      · rcases miss j hj with ⟨hl, hr⟩
        have hhigh : dst < high i := by dsimp [high]; omega
        exact iff_of_true (hl.trans_lt (hs.1 ▸ hhigh)) (hr.trans_lt (hs.2 ▸ hhigh))
    rw [hs.1, hs.2] at ⊢
    simp only [hs.1, hs.2] at comp
    simp only [comp]
  · obtain ⟨j, hj⟩ := existsMatch
    have hne : j ≠ i := fun e => hi (e ▸ hj)
    rcases hit j hj with ⟨hl, hr⟩
    rcases miss i hi with ⟨ml, mr⟩
    have hhigh : dst < high j := by dsimp [high]; omega
    have hn₁ : ¬ visibleScore j < visibleScore i := by rw [hl]; omega
    have hn₂ : ¬ score j < score i := by rw [hr]; omega
    exact iff_of_false (fun h => hn₁ (h.2 _ hne)) (fun h => hn₂ (h.2 _ hne))

private def hasArrival (input : Signal n) : Bool := decide (∃ i, input i = true)

def visibleReadout (seed : Seed) (st : State) (incoming : Afferents 4 8)
    (outgoing : Afferents 8 4) (x : Signal 4) : Signal 4 :=
  let hidden := visibleActivity seed.hidden st.incoming incoming x coincidence .covered
  visibleActivity seed.output st.outgoing outgoing hidden hasArrival .overlap

/-- Beide Schichten behalten den Abruf eines bereits über eine einzelne
Verarbeitungszelle verbundenen Einzelreizes, wenn nur stumme Afferenzen
entfernt werden. Diese Aussage erfordert keinen unveränderten Vollreizabruf. -/
theorem visible_readout_singleton_eq (seed : Seed) (st : State) (cue : Fin 4)
    (hidden : Fin 8) (incoming : Afferents 4 8) (outgoing : Afferents 8 4)
    (hin : ∀ i j, 0 < st.incoming i j → incoming i j = true)
    (hout : ∀ i j, 0 < st.outgoing i j → outgoing i j = true)
    (hh : hiddenActivityWith .covered seed st (singleton cue) = singleton hidden)
    (ho : ∃ i, 0 < st.outgoing i hidden) :
    visibleReadout seed st incoming outgoing (singleton cue) =
      readoutWith .covered seed st (singleton cue) := by
  have hide : visibleActivity seed.hidden st.incoming incoming (singleton cue) coincidence .covered =
      hiddenActivityWith .covered seed st (singleton cue) := by
    rw [visible_hidden_singleton _ _ _ _ _ hin]
    simp [hiddenActivityWith, coincidence_singleton_false]
  simp only [visibleReadout, hide, hh, readoutWith]
  exact visible_singleton_activity_eq_of_match seed.output st.outgoing outgoing hidden
    hasArrival .overlap hout ho

private def learnedPairRow : Synapses 4 1 := fun _ j => if j = 0 ∨ j = 1 then 1 else 0

/-- Wird die stumme Verbindung vom aktiven neuen Eingang entfernt,
kann dieselbe positive Gewichtsmatrix einen Mischreiz als bekannt erkennen. -/
theorem pruning_can_mask_novel_input :
    let input := pairInput 0 2
    let full : Afferents 4 1 := fun _ _ => true
    let pruned : Afferents 4 1 := fun _ j => decide (j ≠ 2)
    (∀ i j, 0 < learnedPairRow i j → pruned i j = true) ∧
    ¬ Recognizes .covered learnedPairRow (visibleInput full input 0) 0 ∧
    Recognizes .covered learnedPairRow (visibleInput pruned input 0) 0 := by
  decide

/-- Ein validierter Wachstumsblock mit höchstens dem freien Gradbudget
überschreitet die lokale Gradgrenze auch nach anschließenden Entfernungen nicht. -/
theorem incoming_degree_bound (old created removed cap : ℕ) (h : old ≤ cap)
    (budget : created ≤ cap - old) : old + created - removed ≤ cap := by
  omega

/-- Ein einzelner lokaler Evidenzbeitrag reicht für das gesamte angegebene
Zeitintervall, wenn schon sein gedämpfter Rest am Ende die Pruning-Schwelle
erreicht. Das bisherige nichtnegative Nutzengedächtnis kann nur helfen. -/
theorem veto_utility_above_threshold {u eta eligibility tau threshold gap : ℝ} (age : ℕ)
    (hu : 0 ≤ u) (heta : 0 ≤ eta) (heta' : eta ≤ 1) (he : 0 ≤ eligibility) (ht : 0 < tau)
    (hend : threshold ≤ NERVA.utilityAtReal (eta * (1 - Real.exp (-eligibility))) gap tau) :
    ∀ dt ≤ gap, threshold ≤ NERVA.utilityAtReal
      (NERVA.utilityUpdate u eta (1 - Real.exp (-eligibility)) age tau) dt tau := by
  intro dt hdt
  let sample := 1 - Real.exp (-eligibility)
  have hs : 0 ≤ sample := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr he))
  have hed : Real.exp (-gap / tau) ≤ Real.exp (-dt / tau) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hdt) ht.le)
  have huold := NERVA.utilityAt_nonneg hu age ht
  have hstep : eta * sample ≤ NERVA.utilityUpdate u eta sample age tau := by
    unfold NERVA.utilityUpdate
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr heta') huold)
  calc
    threshold ≤ NERVA.utilityAtReal (eta * sample) gap tau := hend
    _ ≤ NERVA.utilityAtReal (eta * sample) dt tau := mul_le_mul_of_nonneg_left hed (mul_nonneg heta hs)
    _ ≤ NERVA.utilityAtReal (NERVA.utilityUpdate u eta sample age tau) dt tau :=
      mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le

end Research.RecruitedNetwork
