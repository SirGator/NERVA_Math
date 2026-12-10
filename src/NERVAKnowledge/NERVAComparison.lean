import NERVA.Learning.Improvements
import Reference.FreeEnergy.ReferenceConvergence
import Reference.FreeEnergy.StateInterpretation

/-! # LR-0014: Freie Energie und die bestehende weiche Gewichtsaktualisierung -/

namespace NERVAKnowledge

open Reference.FreeEnergy

variable {O : Type*} [Fintype O]

/-- Der Decoder liegt vor der Wahl der Referenzumwelt fest. Auf dem
Standardintervall ist die Masse von `true` das unveränderte Gewicht. -/
noncomputable def weightInterpretation : StateInterpretation (Set.Icc (0 : ℝ) 1) Bool :=
  fun w => Distribution.bernoulli w.val w.property

/-- Ein Schritt der vorhandenen NERVA-Regel auf ihrem Standardintervall. -/
noncomputable def standardWeightStep (w : Set.Icc (0 : ℝ) 1) (δ : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨NERVA.softUpdate NERVA.WeightBounds.standard w.val δ,
    NERVA.softUpdate_mem NERVA.WeightBounds.standard w.val δ w.property⟩

private theorem lt_standardWeightStep (w : Set.Icc (0 : ℝ) 1) (hw : w.val < 1)
    {δ : ℝ} (hδ : 0 < δ) : w.val < (standardWeightStep w δ).val := by
  have h := NERVA.softUpdate_strict_up NERVA.WeightBounds.standard
    (w := w.val) (delta₁ := 0) hw le_rfl hδ
  rw [NERVA.softUpdate_zero NERVA.WeightBounds.standard w.val w.property] at h
  exact h

/-- Ein positiver lokaler Lerndruck unterhalb der Restdistanz zum Zielposterior
senkt den externen Score strikt. Die Referenzmasse steuert den Schritt nicht. -/
theorem softUpdate_freeEnergy_decreases (m : GenerativeModel Bool O) (o : O)
    (ho : 0 < m.evidence o) (hcell : ∀ s, 0 < m.joint.mass (s, o))
    (w : Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ)
    (hstep : w.val + δ ≤ (m.posterior o ho).mass true) :
    freeEnergy m o (weightInterpretation (standardWeightStep w δ)) <
      freeEnergy m o (weightInterpretation w) := by
  let p := m.posterior o ho
  let next := standardWeightStep w δ
  have ht := p.mass_le_one true
  have hw : w.val < 1 := by linarith [hstep.trans ht]
  have hnext₁ : w.val < next.val := lt_standardWeightStep w hw hδ
  have hnext₂ : next.val ≤ p.mass true := by
    have h := NERVA.softUpdate_le_clamp NERVA.WeightBounds.standard
      (w := w.val) (delta := δ) ⟨w.property.1, hw⟩ hδ.le
    change next.val ≤ max 0 (min 1 (w.val + δ)) at h
    rw [min_eq_right (hstep.trans ht), max_eq_right (by linarith [w.property.1])] at h
    exact h.trans hstep
  have hgap : 0 < p.mass true - w.val := by linarith
  let a := (next.val - w.val) / (p.mass true - w.val)
  have haPos : 0 < a := div_pos (sub_pos.mpr hnext₁) hgap
  have ha : a ∈ Set.Icc 0 1 :=
    ⟨haPos.le, (div_le_one hgap).mpr (sub_le_sub_right hnext₂ _)⟩
  have heq : weightInterpretation next = (weightInterpretation w).mix p a ha := by
    apply Distribution.eq_of_true_mass_eq
    change next.val = (1 - a) * w.val + a * p.mass true
    have h := div_mul_cancel₀ (next.val - w.val) hgap.ne'
    change a * (p.mass true - w.val) = next.val - w.val at h
    linarith
  have hne : weightInterpretation w ≠ p := by
    intro h
    have hw' := congrArg (fun q : Distribution Bool => q.mass true) h
    change w.val = p.mass true at hw'
    linarith
  change freeEnergy m o (weightInterpretation next) < _
  rw [heq]
  exact posterior_mix_lt m o ho _ (fun s _ => hcell s) hne ha haPos

/-- Ein maskierter LTP-Paarbeitrag senkt den Score, wenn er seinen lokalen
Korrekturterm übertrifft und bereits die Amplitude in die Restdistanz passt.
Der Ausdruck modelliert eine Paargelegenheit mit anschließender weicher
Aktualisierung, ohne spätere Änderungen aus demselben Ereignisstapel. -/
theorem maskedPairLTP_freeEnergy_decreases (m : GenerativeModel Bool O) (o : O)
    (ho : 0 < m.evidence o) (hcell : ∀ s, 0 < m.joint.mass (s, o)) (w : Set.Icc (0 : ℝ) 1)
    {dt window tau amplitude baseline : ℝ} (hdt : 0 ≤ dt) (hwindow : 0 < window)
    (htau : 0 < tau) (hamp : 0 < amplitude) (hbase : 0 ≤ baseline)
    (hpair : baseline < NERVA.maskedKernelReal dt window tau)
    (hroom : w.val + amplitude ≤ (m.posterior o ho).mass true) :
    freeEnergy m o (weightInterpretation (standardWeightStep w
      (amplitude * (NERVA.maskedKernelReal dt window tau - baseline)))) <
      freeEnergy m o (weightInterpretation w) := by
  have hkernel : NERVA.stdpKernelReal dt tau ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdt) htau.le)
  have hmask := (NERVA.maskedKernelReal_le_kernel dt window tau hwindow htau).trans hkernel
  have hle : NERVA.maskedKernelReal dt window tau - baseline ≤ 1 := by linarith
  exact softUpdate_freeEnergy_decreases m o ho hcell w (mul_pos hamp (sub_pos.mpr hpair))
    ((add_le_add le_rfl (mul_le_of_le_one_right hamp.le hle)).trans hroom)

/-- Derselbe lokale Schritt erhöht den Score strikt, wenn das Gewicht bereits
den Posterior darstellt. Damit ist die Abnahme keine Eigenschaft jedes Schritts. -/
theorem softUpdate_freeEnergy_increases_from_posterior (m : GenerativeModel Bool O) (o : O)
    (ho : 0 < m.evidence o) (hcell : ∀ s, 0 < m.joint.mass (s, o))
    (w : Set.Icc (0 : ℝ) 1) (hw : w.val = (m.posterior o ho).mass true)
    {δ : ℝ} (hδ : 0 < δ) :
    freeEnergy m o (weightInterpretation w) <
      freeEnergy m o (weightInterpretation (standardWeightStep w δ)) := by
  let p := m.posterior o ho
  have hf : 0 < p.mass false := div_pos (hcell false) ho
  have htotal := p.total
  rw [Fintype.sum_bool] at htotal
  have hwlt : w.val < 1 := by linarith
  have hnext := lt_standardWeightStep w hwlt hδ
  have hq : weightInterpretation w = p := Distribution.eq_of_true_mass_eq hw
  have hmin := (freeEnergy_eq_min_iff m o ho (weightInterpretation w) (fun s _ => hcell s)).mpr hq
  rw [hmin]
  apply lt_of_le_of_ne (neg_log_evidence_le_freeEnergy m o ho _ (fun s _ => hcell s))
  intro heq
  have heq' := (freeEnergy_eq_min_iff m o ho
    (weightInterpretation (standardWeightStep w δ)) (fun s _ => hcell s)).mp heq.symm
  have hmass := congrArg (fun q : Distribution Bool => q.mass true) heq'
  change (standardWeightStep w δ).val = p.mass true at hmass
  linarith

end NERVAKnowledge
