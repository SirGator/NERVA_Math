import Reference.FreeEnergy.FreeEnergyBounds

/-! # Referenzdynamik der Posterior-Relaxation -/

open scoped BigOperators Topology
open Filter InformationTheory

namespace Reference.FreeEnergy

open Knowledge.Mathematics.EntropyAndDivergence (divergence)

variable {S O : Type*} [Fintype S] [Fintype O]

/-- Die Abweichung vom Minimum schrumpft um mindestens den Faktor `1 - a`. -/
theorem posterior_mix_gap_le (m : GenerativeModel S O) (o : O) (ho : 0 < m.evidence o)
    (q : Distribution S) (hq : m.Supports o q) {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    freeEnergy m o (q.mix (m.posterior o ho) a ha) + Real.log (m.evidence o) ≤
      (1 - a) * (freeEnergy m o q + Real.log (m.evidence o)) := by
  let p := m.posterior o ho
  have hmix := m.supports_mix o hq (m.posterior_supports o ho) ha
  rw [freeEnergy_eq_divergence_sub_log_evidence m o ho _ hmix,
    freeEnergy_eq_divergence_sub_log_evidence m o ho q hq, sub_add_cancel, sub_add_cancel]
  rw [divergence_eq_sum_klFun _ p (supportedOn_posterior m o ho _ hmix),
    divergence_eq_sum_klFun q p (supportedOn_posterior m o ho q hq), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  by_cases hz : p.mass s = 0
  · simp [hz]
  have hr : (q.mix p a ha).mass s / p.mass s = (1 - a) * (q.mass s / p.mass s) + a * 1 := by
    simp only [Distribution.mix, add_div, mul_div_assoc, div_self hz]
  have hconv := convexOn_klFun.2
    (show q.mass s / p.mass s ∈ Set.Ici 0 from div_nonneg (q.nonneg s) (p.nonneg s))
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
    (sub_nonneg.mpr ha.2) ha.1 (show 1 - a + a = 1 by ring)
  simp only [smul_eq_mul, klFun_one, mul_zero, add_zero] at hconv
  rw [hr, mul_left_comm (1 - a)]
  exact mul_le_mul_of_nonneg_left hconv (p.nonneg s)

theorem posterior_mix_le (m : GenerativeModel S O) (o : O) (ho : 0 < m.evidence o)
    (q : Distribution S) (hq : m.Supports o q) {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    freeEnergy m o (q.mix (m.posterior o ho) a ha) ≤ freeEnergy m o q := by
  have hgap := neg_log_evidence_le_freeEnergy m o ho q hq
  nlinarith [posterior_mix_gap_le m o ho q hq ha,
    mul_nonneg ha.1 (show 0 ≤ freeEnergy m o q + Real.log (m.evidence o) by linarith)]

theorem posterior_mix_lt (m : GenerativeModel S O) (o : O) (ho : 0 < m.evidence o)
    (q : Distribution S) (hq : m.Supports o q) (hne : q ≠ m.posterior o ho)
    {a : ℝ} (ha : a ∈ Set.Icc 0 1) (haPos : 0 < a) :
    freeEnergy m o (q.mix (m.posterior o ho) a ha) < freeEnergy m o q := by
  have hgap := lt_of_le_of_ne (neg_log_evidence_le_freeEnergy m o ho q hq)
    (Ne.symm (fun h => hne ((freeEnergy_eq_min_iff m o ho q hq).mp h)))
  nlinarith [posterior_mix_gap_le m o ho q hq ha,
    mul_pos haPos (show 0 < freeEnergy m o q + Real.log (m.evidence o) by linarith)]

/-- Wiederholte Relaxation zur selben Posteriorverteilung. -/
noncomputable def posteriorIterate (m : GenerativeModel S O) (o : O) (ho : 0 < m.evidence o)
    (q : Distribution S) (a : ℝ) (ha : a ∈ Set.Icc 0 1) : ℕ → Distribution S
  | 0 => q
  | n + 1 => (posteriorIterate m o ho q a ha n).mix (m.posterior o ho) a ha

theorem posteriorIterate_supports (m : GenerativeModel S O) (o : O) (ho : 0 < m.evidence o)
    (q : Distribution S) (hq : m.Supports o q) {a : ℝ} (ha : a ∈ Set.Icc 0 1) (n : ℕ) :
    m.Supports o (posteriorIterate m o ho q a ha n) := by
  induction n with
  | zero => exact hq
  | succ n ih => exact m.supports_mix o ih (m.posterior_supports o ho) ha

theorem posteriorIterate_succ_le (m : GenerativeModel S O) (o : O) (ho : 0 < m.evidence o)
    (q : Distribution S) (hq : m.Supports o q) {a : ℝ} (ha : a ∈ Set.Icc 0 1) (n : ℕ) :
    freeEnergy m o (posteriorIterate m o ho q a ha (n + 1)) ≤
      freeEnergy m o (posteriorIterate m o ho q a ha n) :=
  posterior_mix_le m o ho _ (posteriorIterate_supports m o ho q hq ha n) ha

theorem posteriorIterate_gap_le (m : GenerativeModel S O) (o : O) (ho : 0 < m.evidence o)
    (q : Distribution S) (hq : m.Supports o q) {a : ℝ} (ha : a ∈ Set.Icc 0 1) (n : ℕ) :
    freeEnergy m o (posteriorIterate m o ho q a ha n) + Real.log (m.evidence o) ≤
      (1 - a) ^ n * (freeEnergy m o q + Real.log (m.evidence o)) := by
  induction n with
  | zero => simp [posteriorIterate]
  | succ n ih =>
    calc
      _ ≤ (1 - a) * (freeEnergy m o (posteriorIterate m o ho q a ha n) + Real.log (m.evidence o)) :=
        posterior_mix_gap_le m o ho _ (posteriorIterate_supports m o ho q hq ha n) ha
      _ ≤ (1 - a) * ((1 - a) ^ n * (freeEnergy m o q + Real.log (m.evidence o))) :=
        mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ha.2)
      _ = _ := by rw [pow_succ]; ring

theorem posteriorIterate_tendsto_min (m : GenerativeModel S O) (o : O) (ho : 0 < m.evidence o)
    (q : Distribution S) (hq : m.Supports o q) {a : ℝ} (ha : a ∈ Set.Icc 0 1) (haPos : 0 < a) :
    Tendsto (fun n => freeEnergy m o (posteriorIterate m o ho q a ha n))
      atTop (𝓝 (-Real.log (m.evidence o))) := by
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr ha.2)
    (sub_lt_self 1 haPos)).mul_const (freeEnergy m o q + Real.log (m.evidence o))
  have hgap : Tendsto (fun n => freeEnergy m o (posteriorIterate m o ho q a ha n) +
      Real.log (m.evidence o)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (posteriorIterate_gap_le m o ho q hq ha) (by simpa using hpow)
    have h := neg_log_evidence_le_freeEnergy m o ho _ (posteriorIterate_supports m o ho q hq ha n)
    linarith
  simpa using hgap.sub_const (Real.log (m.evidence o))

end Reference.FreeEnergy
