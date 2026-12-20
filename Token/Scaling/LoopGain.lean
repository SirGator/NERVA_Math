/-
# NERVA Token — Gewichtsschranke und gemeinsame Gewichtsskalierung

Die Kalibrierung im Modell skaliert **alle** Gewichte gemeinsam, bis der
gemessene Antrieb eines Neurons einen Zielwert trifft, und das Training begrenzt
die Summe der eingehenden Gewichtsmagnituden pro Neuron. Diese Datei hält die
beiden Eigenschaften fest, auf denen das beruht.

Zentrale Sätze:

* `incomingBudget_scaleWeights` — das Budget skaliert exakt mit dem Faktor.
* `gatedAggregate_scaleWeights` — das Aggregat skaliert exakt mit dem Faktor.
  Die Linearität gilt bei festgehaltenen Gates und Quellausgaben. In einem
  rekurrenten Lauf ändern sich beide mit der Gewichtsskala; die Messfunktion
  der Kalibrierung braucht daher eine eigene Prüfung.
* `abs_gatedAggregate_le_budget` — bei beschränkten Ausgaben und beschränkter
  Summe der eingehenden Gewichte bleibt das Aggregat eines Neurons beschränkt.
* `abs_gatedAggregate_scale_le_budget` — dieselbe Schranke für skalierte
  Gewichte.

Grenze dieser Datei: Hier steht die Schranke **eines** Aggregats. Dass die
gesamte Schleife kontrahiert, braucht zusätzlich die Zellendynamik aus
`Token.Neurons.StateTransitions`; das ist hier nicht bewiesen.
-/
import Mathlib
import NERVA.Core.Basic
import Token.Routing.Gating

namespace NERVA.Token

noncomputable section

/-- Summe der eingehenden Gewichtsmagnituden eines Neurons. -/
def incomingBudget {ι : Type} (s : Finset ι) (w : ι → Weight) : ℝ :=
  ∑ i ∈ s, (w i).value

/-- Alle Gewichte gemeinsam mit `c ≥ 0` skaliert. -/
def scaleWeights {ι : Type} (c : ℝ) (hc : 0 ≤ c) (w : ι → Weight) : ι → Weight :=
  fun i => Weight.ofNonneg (c * (w i).value) (mul_nonneg hc (w i).nonneg)

@[simp] theorem scaleWeights_value {ι : Type} (c : ℝ) (hc : 0 ≤ c) (w : ι → Weight) (i : ι) :
    (scaleWeights c hc w i).value = c * (w i).value := rfl

/-- Das Budget skaliert exakt mit dem gemeinsamen Faktor. -/
theorem incomingBudget_scaleWeights {ι : Type} (s : Finset ι) (c : ℝ) (hc : 0 ≤ c)
    (w : ι → Weight) :
    incomingBudget s (scaleWeights c hc w) = c * incomingBudget s w := by
  simp only [incomingBudget, scaleWeights_value, Finset.mul_sum]

/-- Das Aggregat skaliert exakt mit dem gemeinsamen Faktor. -/
theorem gatedAggregate_scaleWeights {ι : Type} (s : Finset ι) (c : ℝ) (hc : 0 ≤ c)
    (g : ι → ℝ) (w : ι → Weight) (y : ι → ℝ) :
    gatedAggregate s g (scaleWeights c hc w) y = c * gatedAggregate s g w y := by
  unfold gatedAggregate
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [gated, scaleWeights_value]
  ring

/-- **Schranke des Aggregats.** Gilt `|y i| ≤ M` für alle Quellen und ist die
Summe der eingehenden Gewichte höchstens `B`, bleibt das Aggregat unter `B * M`. -/
theorem abs_gatedAggregate_le_budget {ι : Type} (s : Finset ι) (g : ι → ℝ) (w : ι → Weight)
    (y : ι → ℝ) (hg : ∀ i ∈ s, IsGate (g i)) (M : ℝ) (hM : 0 ≤ M)
    (hy : ∀ i ∈ s, |y i| ≤ M) (B : ℝ) (hB : incomingBudget s w ≤ B) :
    |gatedAggregate s g w y| ≤ B * M := by
  calc |gatedAggregate s g w y|
      ≤ ∑ i ∈ s, (w i).value * |y i| := abs_gatedAggregate_le s g w y hg
    _ ≤ ∑ i ∈ s, (w i).value * M := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact mul_le_mul_of_nonneg_left (hy i hi) (w i).nonneg
    _ = incomingBudget s w * M := by rw [incomingBudget, Finset.sum_mul]
    _ ≤ B * M := mul_le_mul_of_nonneg_right hB hM

/-- Dieselbe Schranke für gemeinsam skalierte Gewichte. -/
theorem abs_gatedAggregate_scale_le_budget {ι : Type} (s : Finset ι) (c : ℝ) (hc : 0 ≤ c)
    (g : ι → ℝ) (w : ι → Weight) (y : ι → ℝ) (hg : ∀ i ∈ s, IsGate (g i))
    (M : ℝ) (hM : 0 ≤ M) (hy : ∀ i ∈ s, |y i| ≤ M) (B : ℝ)
    (hB : incomingBudget s w ≤ B) :
    |gatedAggregate s g (scaleWeights c hc w) y| ≤ c * (B * M) := by
  rw [gatedAggregate_scaleWeights, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left
    (abs_gatedAggregate_le_budget s g w y hg M hM hy B hB) hc

end
end NERVA.Token
