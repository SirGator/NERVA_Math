import Reference.FreeEnergy.VariationalFreeEnergy
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-! # Schranken und eindeutiges Minimum -/

open scoped BigOperators

namespace Reference.FreeEnergy

open InformationTheory
open Knowledge.Mathematics.EntropyAndDivergence (divergence klTerm SupportedOn)

variable {S O : Type*} [Fintype S] [Fintype O]

private theorem zero_mass_of_supported {q p : Distribution S}
    (h : SupportedOn q.mass p.mass) {s : S} (hp : p.mass s = 0) : q.mass s = 0 :=
  le_antisymm (not_lt.mp (fun hq => (h s hq).ne' hp)) (q.nonneg s)

/-- Die Mathlib-KL-Funktion summiert dieselbe Divergenz für normierte Massen. -/
theorem divergence_eq_sum_klFun (q p : Distribution S) (h : SupportedOn q.mass p.mass) :
    divergence q.mass p.mass = ∑ s, p.mass s * klFun (q.mass s / p.mass s) := by
  have hterm (s : S) :
      p.mass s * klFun (q.mass s / p.mass s) = klTerm (q.mass s) (p.mass s) + p.mass s - q.mass s := by
    by_cases hz : p.mass s = 0
    · simp [hz, zero_mass_of_supported h hz, klTerm]
    have hcancel : p.mass s * (q.mass s / p.mass s) = q.mass s := by field_simp
    simp only [klFun_apply, klTerm, mul_sub, mul_add, mul_one, ← mul_assoc, hcancel]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, q.total, p.total, add_sub_cancel_right]
  rfl

theorem divergence_nonneg (q p : Distribution S) (h : SupportedOn q.mass p.mass) :
    0 ≤ divergence q.mass p.mass := by
  rw [divergence_eq_sum_klFun q p h]
  exact Finset.sum_nonneg fun s _ => mul_nonneg (p.nonneg s)
    (klFun_nonneg (div_nonneg (q.nonneg s) (p.nonneg s)))

theorem divergence_eq_zero_iff (q p : Distribution S) (h : SupportedOn q.mass p.mass) :
    divergence q.mass p.mass = 0 ↔ q = p := by
  rw [divergence_eq_sum_klFun q p h]
  constructor
  · intro hsum
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (p.nonneg s)
      (klFun_nonneg (div_nonneg (q.nonneg s) (p.nonneg s)))).mp hsum
    apply Distribution.ext
    funext s
    by_cases hz : p.mass s = 0
    · rw [zero_mass_of_supported h hz, hz]
    have hkl := (mul_eq_zero.mp (hterm s (Finset.mem_univ s))).resolve_left hz
    have hratio := (klFun_eq_zero_iff (div_nonneg (q.nonneg s) (p.nonneg s))).mp hkl
    simpa using (div_eq_iff hz).mp hratio
  · rintro rfl
    apply Finset.sum_eq_zero
    intro s _
    by_cases hz : q.mass s = 0 <;> simp [hz, klFun_one]

theorem supportedOn_posterior (m : GenerativeModel S O) (o : O) (ho : 0 < m.evidence o)
    (q : Distribution S) (hq : m.Supports o q) : SupportedOn q.mass (m.posterior o ho).mass :=
  fun s hs => div_pos (hq s hs) ho

theorem neg_log_evidence_le_freeEnergy (m : GenerativeModel S O) (o : O)
    (ho : 0 < m.evidence o) (q : Distribution S) (hq : m.Supports o q) :
    -Real.log (m.evidence o) ≤ freeEnergy m o q := by
  rw [freeEnergy_eq_divergence_sub_log_evidence m o ho q hq]
  linarith [divergence_nonneg q (m.posterior o ho) (supportedOn_posterior m o ho q hq)]

theorem freeEnergy_eq_min_iff (m : GenerativeModel S O) (o : O)
    (ho : 0 < m.evidence o) (q : Distribution S) (hq : m.Supports o q) :
    freeEnergy m o q = -Real.log (m.evidence o) ↔ q = m.posterior o ho := by
  rw [freeEnergy_eq_divergence_sub_log_evidence m o ho q hq, sub_eq_iff_eq_add, neg_add_cancel]
  exact divergence_eq_zero_iff q (m.posterior o ho) (supportedOn_posterior m o ho q hq)

/-- Eine Untergrenze der verwendeten gemeinsamen Massen liefert eine obere Energieschranke. -/
theorem freeEnergy_le_neg_log (m : GenerativeModel S O) (o : O) (q : Distribution S)
    {ε : ℝ} (hε : 0 < ε) (hcell : ∀ s, 0 < q.mass s → ε ≤ m.joint.mass (s, o)) :
    freeEnergy m o q ≤ -Real.log ε := by
  unfold freeEnergy divergence
  rw [← one_mul (-Real.log ε), ← q.total, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s _
  by_cases hz : q.mass s = 0
  · simp [klTerm, hz]
  have hq : 0 < q.mass s := lt_of_le_of_ne (q.nonneg s) (Ne.symm hz)
  have hp := hε.trans_le (hcell s hq)
  have hratio : q.mass s / m.joint.mass (s, o) ≤ 1 / ε := by
    apply (div_le_div_iff₀ hp hε).mpr
    simpa using (mul_le_of_le_one_left hε.le (q.mass_le_one s)).trans (hcell s hq)
  have hlog := Real.log_le_log (div_pos hq hp) hratio
  rw [Real.log_div one_ne_zero hε.ne', Real.log_one, zero_sub] at hlog
  exact mul_le_mul_of_nonneg_left hlog hq.le

end Reference.FreeEnergy
