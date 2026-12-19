/-
# NERVA Token — Mehrziel-Bewertung und Pareto-Optimalität

Der Forschungsplan (§5) bewertet eine Architekturvariante nicht nur nach
Modellqualität, sondern nach einem Vektor

  `(L_validation, N_parameters, C_inference, C_training, M_memory, T_latency)`

der **komponentenweise minimiert** wird. Das ist ein Mehrzielproblem: es gibt
möglicherweise keine einzige beste Architektur, sondern mehrere sinnvolle
Kompromisse.

Diese Datei formalisiert genau das Auswahlkriterium und sonst nichts — sie
bewertet keine Variante, sie rechnet nichts aus und sie enthält keine
Gewichtung der Ziele.

Zentrale Sätze:

* `dominates_irrefl` / `dominates_asymm` / `dominates_trans` — Dominanz ist eine
  strikte partielle Ordnung.
* `dominates_iff_lt` — Dominanz ist genau die strikte Ordnung der
  komponentenweisen Ordnung `NoWorse`.
* `not_dominates_of_higher_cost` — weniger Parameter dominieren nicht, wenn
  dafür die Inferenzkosten steigen (die Warnung des Plans).
* `not_paretoOptimal_of_dominated` — ein dominierter Kandidat ist nie
  Pareto-optimal.
* `paretoOptimal_singleton` / `paretoOptimal_exists` — die Pareto-Front ist
  nicht leer, sobald es mindestens einen Kandidaten gibt.
-/
import Mathlib

namespace NERVA.Token

/-- Zielfunktionen eines Architekturvergleichs (Plan §5). Alle werden minimiert. -/
structure Objectives where
  /-- Validierungs-Loss `L_validation`. -/
  validationLoss : ℝ
  /-- Parameterzahl `N_parameters`. -/
  parameters : ℝ
  /-- Inferenzkosten `C_inference`. -/
  inferenceCost : ℝ
  /-- Trainingskosten `C_training`. -/
  trainingCost : ℝ
  /-- Speicherbedarf `M_memory`. -/
  memory : ℝ
  /-- Latenz `T_latency`. -/
  latency : ℝ

/-- `a` ist in **keiner** Komponente schlechter als `b`. -/
def NoWorse (a b : Objectives) : Prop :=
  a.validationLoss ≤ b.validationLoss ∧ a.parameters ≤ b.parameters
    ∧ a.inferenceCost ≤ b.inferenceCost ∧ a.trainingCost ≤ b.trainingCost
    ∧ a.memory ≤ b.memory ∧ a.latency ≤ b.latency

/-- `a` ist in **mindestens einer** Komponente echt besser als `b`. -/
def Better (a b : Objectives) : Prop :=
  a.validationLoss < b.validationLoss ∨ a.parameters < b.parameters
    ∨ a.inferenceCost < b.inferenceCost ∨ a.trainingCost < b.trainingCost
    ∨ a.memory < b.memory ∨ a.latency < b.latency

/-- `a` dominiert `b`: nirgends schlechter und irgendwo echt besser. -/
def Dominates (a b : Objectives) : Prop := NoWorse a b ∧ Better a b

/-- `a` ist Pareto-optimal in `S`, wenn kein Kandidat aus `S` es dominiert. -/
def ParetoOptimal (S : Set Objectives) (a : Objectives) : Prop :=
  a ∈ S ∧ ∀ b ∈ S, ¬ Dominates b a

/-- Dominanz verträgt sich nicht mit der umgekehrten Ordnung. -/
theorem not_noWorse_of_dominates {a b : Objectives} (h : Dominates a b) : ¬ NoWorse b a := by
  rintro hba
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.1
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hba
  rcases h.2 with hlt | hlt | hlt | hlt | hlt | hlt
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

/-- Ist `a` nirgends schlechter und `b` nicht nirgends schlechter, ist `a`
irgendwo echt besser. -/
theorem better_of_not_noWorse {a b : Objectives} (hab : NoWorse a b) (hnb : ¬ NoWorse b a) :
    Better a b := by
  by_contra h
  apply hnb
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hab
  have n1 : ¬ a.validationLoss < b.validationLoss := fun h' => h (Or.inl h')
  have n2 : ¬ a.parameters < b.parameters := fun h' => h (Or.inr (Or.inl h'))
  have n3 : ¬ a.inferenceCost < b.inferenceCost :=
    fun h' => h (Or.inr (Or.inr (Or.inl h')))
  have n4 : ¬ a.trainingCost < b.trainingCost :=
    fun h' => h (Or.inr (Or.inr (Or.inr (Or.inl h'))))
  have n5 : ¬ a.memory < b.memory :=
    fun h' => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))
  have n6 : ¬ a.latency < b.latency :=
    fun h' => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Die komponentenweise Ordnung macht die Ziele zu einer partiellen Ordnung. -/
instance : PartialOrder Objectives where
  le := NoWorse
  lt := Dominates
  le_refl a := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  le_trans a b c hab hbc :=
    ⟨le_trans hab.1 hbc.1, le_trans hab.2.1 hbc.2.1, le_trans hab.2.2.1 hbc.2.2.1,
      le_trans hab.2.2.2.1 hbc.2.2.2.1, le_trans hab.2.2.2.2.1 hbc.2.2.2.2.1,
      le_trans hab.2.2.2.2.2 hbc.2.2.2.2.2⟩
  lt_iff_le_not_ge a b :=
    ⟨fun h => ⟨h.1, fun hba => not_noWorse_of_dominates h hba⟩,
      fun h => ⟨h.1, better_of_not_noWorse h.1 h.2⟩⟩
  le_antisymm a b hab hba := by
    cases a
    cases b
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hab
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hba
    simp only [Objectives.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Dominanz ist genau die strikte Ordnung der komponentenweisen Ordnung. -/
theorem dominates_iff_lt {a b : Objectives} : Dominates a b ↔ a < b := Iff.rfl

/-- Dominanz ist irreflexiv. -/
theorem dominates_irrefl (a : Objectives) : ¬ Dominates a a := by
  rintro ⟨_, hbetter⟩
  rcases hbetter with h | h | h | h | h | h <;> exact lt_irrefl _ h

/-- Dominanz ist asymmetrisch. -/
theorem dominates_asymm {a b : Objectives} (h : Dominates a b) : ¬ Dominates b a := by
  rintro hba
  exact not_noWorse_of_dominates h hba.1

/-- Dominanz ist transitiv. -/
theorem dominates_trans {a b c : Objectives} (hab : Dominates a b) (hbc : Dominates b c) :
    Dominates a c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hab.1
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hbc.1
  refine ⟨⟨le_trans h1 g1, le_trans h2 g2, le_trans h3 g3, le_trans h4 g4, le_trans h5 g5,
    le_trans h6 g6⟩, ?_⟩
  rcases hab.2 with h | h | h | h | h | h
  · left; exact lt_of_lt_of_le h g1
  · right; left; exact lt_of_lt_of_le h g2
  · right; right; left; exact lt_of_lt_of_le h g3
  · right; right; right; left; exact lt_of_lt_of_le h g4
  · right; right; right; right; left; exact lt_of_lt_of_le h g5
  · right; right; right; right; right; exact lt_of_lt_of_le h g6

/-- **Die Warnung des Plans.** Steigen die Inferenzkosten, dominiert ein Kandidat
nicht — auch nicht, wenn er weniger Parameter hat. Ein kleineres Modell ist nicht
automatisch besser. -/
theorem not_dominates_of_higher_cost {a b : Objectives}
    (hcost : b.inferenceCost < a.inferenceCost) : ¬ Dominates a b := by
  rintro ⟨hnw, _⟩
  obtain ⟨_, _, h3, _, _, _⟩ := hnw
  linarith

/-- Ein dominierter Kandidat ist nie Pareto-optimal. -/
theorem not_paretoOptimal_of_dominated {S : Set Objectives} {a b : Objectives}
    (hb : b ∈ S) (h : Dominates b a) : ¬ ParetoOptimal S a := by
  rintro ⟨_, hall⟩
  exact hall b hb h

/-- Ein einzelner Kandidat ist immer Pareto-optimal. -/
theorem paretoOptimal_singleton (a : Objectives) : ParetoOptimal {a} a := by
  refine ⟨Set.mem_singleton a, ?_⟩
  intro b hb hdom
  rw [Set.mem_singleton_iff] at hb
  rw [hb] at hdom
  exact dominates_irrefl a hdom

/-- **Die Pareto-Front ist nicht leer.** Jede endliche, nicht leere Kandidatenmenge
hat mindestens einen nicht dominierten Kandidaten. -/
theorem paretoOptimal_exists (S : Finset Objectives) (hS : S.Nonempty) :
    ∃ a ∈ S, ParetoOptimal (S : Set Objectives) a := by
  obtain ⟨m, hm, hmin⟩ := S.exists_minimal hS
  refine ⟨m, hm, ⟨Finset.mem_coe.mpr hm, ?_⟩⟩
  intro b hb hdom
  have hmb : NoWorse m b := hmin (Finset.mem_coe.mp hb) hdom.1
  exact not_noWorse_of_dominates hdom hmb

end NERVA.Token
