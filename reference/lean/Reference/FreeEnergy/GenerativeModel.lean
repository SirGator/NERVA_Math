import Mathlib

/-! # Endliche gemeinsame Wahrscheinlichkeitsmodelle -/

open scoped BigOperators

namespace Reference.FreeEnergy

variable {S O : Type*} [Fintype S] [Fintype O]

/-- Eine normierte, nichtnegative Massenfunktion auf einem endlichen Typ. -/
@[ext] structure Distribution (S : Type*) [Fintype S] where
  mass : S → ℝ
  nonneg : ∀ s, 0 ≤ mass s
  total : ∑ s, mass s = 1

namespace Distribution

theorem mass_le_one (q : Distribution S) (s : S) : q.mass s ≤ 1 := by
  rw [← q.total]
  exact Finset.single_le_sum (fun i _ => q.nonneg i) (Finset.mem_univ s)

/-- Transportiert Masse durch eine konvexe Mischung mit Gewicht `a` für `p`. -/
noncomputable def mix (q p : Distribution S) (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    Distribution S where
  mass s := (1 - a) * q.mass s + a * p.mass s
  nonneg s := add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (q.nonneg s))
    (mul_nonneg ha.1 (p.nonneg s))
  total := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, q.total, p.total]; ring

end Distribution

/-- Die Referenzumwelt legt die gemeinsame Verteilung von Zustand und Beobachtung fest. -/
structure GenerativeModel (S O : Type*) [Fintype S] [Fintype O] where
  joint : Distribution (S × O)

namespace GenerativeModel

/-- Evidenz der Beobachtung `o`, also die Marginalmasse über alle Zustände. -/
noncomputable def evidence (m : GenerativeModel S O) (o : O) : ℝ :=
  ∑ s, m.joint.mass (s, o)

/-- Der exakte Posterior existiert hier nur für Beobachtungen positiver Evidenz. -/
noncomputable def posterior (m : GenerativeModel S O) (o : O)
    (ho : 0 < m.evidence o) : Distribution S where
  mass s := m.joint.mass (s, o) / m.evidence o
  nonneg s := div_nonneg (m.joint.nonneg (s, o)) ho.le
  total := by rw [← Finset.sum_div]; exact div_self ho.ne'

/-- Jede von `q` benutzte gemeinsame Zelle hat positive Referenzmasse. -/
def Supports (m : GenerativeModel S O) (o : O) (q : Distribution S) : Prop :=
  ∀ s, 0 < q.mass s → 0 < m.joint.mass (s, o)

theorem posterior_supports (m : GenerativeModel S O) (o : O) (ho : 0 < m.evidence o) :
    m.Supports o (m.posterior o ho) :=
  fun _ hs => (div_pos_iff_of_pos_right ho).mp hs

theorem supports_mix (m : GenerativeModel S O) (o : O) {q p : Distribution S}
    (hq : m.Supports o q) (hp : m.Supports o p) {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    m.Supports o (q.mix p a ha) := by
  intro s hs
  by_contra! hz
  have hq₀ : q.mass s = 0 := le_antisymm (not_lt.mp (fun h => hz.not_gt (hq s h))) (q.nonneg s)
  have hp₀ : p.mass s = 0 := le_antisymm (not_lt.mp (fun h => hz.not_gt (hp s h))) (p.nonneg s)
  simp [Distribution.mix, hq₀, hp₀] at hs

end GenerativeModel
end Reference.FreeEnergy
