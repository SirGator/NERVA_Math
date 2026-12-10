import Reference.FreeEnergy.GenerativeModel
import Knowledge.Mathematics.EntropyAndDivergence

/-! # Variationale freie Energie für eine feste Beobachtung -/

open scoped BigOperators

namespace Reference.FreeEnergy

open Knowledge.Mathematics.EntropyAndDivergence (divergence klTerm)

variable {S O : Type*} [Fintype S] [Fintype O]

/-- `∑ s, q(s) log(q(s) / p(s,o))`. Die reellwertige Auswertung als
freie Energie setzt `m.Supports o q` voraus. Terme mit `q(s) = 0` sind null. -/
noncomputable def freeEnergy (m : GenerativeModel S O) (o : O) (q : Distribution S) : ℝ :=
  divergence q.mass (fun s => m.joint.mass (s, o))

/-- Die Evidenzzerlegung für approximative Verteilungen mit gültigem Träger. -/
theorem freeEnergy_eq_divergence_sub_log_evidence (m : GenerativeModel S O) (o : O)
    (ho : 0 < m.evidence o) (q : Distribution S) (hq : m.Supports o q) :
    freeEnergy m o q = divergence q.mass (m.posterior o ho).mass - Real.log (m.evidence o) := by
  unfold freeEnergy divergence
  rw [← one_mul (Real.log (m.evidence o)), ← q.total, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hz : q.mass s = 0
  · simp [klTerm, hz]
  have hqPos : 0 < q.mass s := lt_of_le_of_ne (q.nonneg s) (Ne.symm hz)
  have hj := hq s hqPos
  have hratio : q.mass s / (m.posterior o ho).mass s =
      (q.mass s / m.joint.mass (s, o)) * m.evidence o := by
    change q.mass s / (m.joint.mass (s, o) / m.evidence o) = _
    rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  unfold klTerm
  rw [hratio, Real.log_mul (div_pos hqPos hj).ne' ho.ne']
  ring

end Reference.FreeEnergy
