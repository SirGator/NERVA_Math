import NERVA.Learning.Utility
import Reference.InformationTheory.FiniteReadout

/-! # Kapazitäts- und Haltedauergrenzen im wachsenden Netzwerk -/

namespace Research.RecruitedScaling

open NERVA

/-- Die ursprünglichen gepaarten Reize und ihre Mischreize benötigen
verschiedene native Ausgänge, wenn alle gleichzeitig unterscheidbar bleiben. -/
theorem pair_and_mixture_output_budget {pairs mixtures outputs : ℕ}
    (answer : Fin pairs ⊕ Fin mixtures → Option (Fin outputs))
    (h : Reference.FiniteReadout.Selective answer) : pairs + mixtures ≤ outputs := by
  simpa using Reference.FiniteReadout.old_and_new_count_le_output_count answer h

/-- Nach Ablauf der aus der größtmöglichen Nutzbarkeit `1` berechneten
Kreuzungszeit liegt jede seitdem unaufgefrischte Spur unter der Schwelle. -/
theorem utility_below_threshold_after_upper_crossing {u theta tau elapsed : ℝ}
    (hu : u ≤ 1) (hpos : 0 < theta) (hlimit : theta < 1) (htau : 0 < tau)
    (hgap : crossingTime 1 theta tau < elapsed) : utilityAtReal u elapsed tau < theta := by
  have hunit := utilityAtReal_crossing (u0 := 1) hlimit hpos htau
  have hdecay : Real.exp (-elapsed / tau) < Real.exp (-crossingTime 1 theta tau / tau) := by
    apply Real.exp_lt_exp.mpr
    exact (div_lt_div_iff_of_pos_right htau).mpr (neg_lt_neg hgap)
  calc
    _ ≤ utilityAtReal 1 elapsed tau := mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
    _ < utilityAtReal 1 (crossingTime 1 theta tau) tau := by simpa [utilityAtReal] using hdecay
    _ = _ := hunit

/-- Eine beobachtete Nutzenspur bleibt bis zu ihrer berechneten
Kreuzungszeit mindestens so groß wie die Pruning-Schwelle. -/
theorem utility_above_threshold_before_crossing {u theta tau elapsed : ℝ}
    (hpos : 0 < theta) (hu : theta < u) (htau : 0 < tau)
    (hgap : elapsed ≤ crossingTime u theta tau) : theta ≤ utilityAtReal u elapsed tau := by
  rw [← utilityAtReal_crossing hu hpos htau]
  unfold utilityAtReal
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hgap) htau.le))
    (hpos.trans hu).le

end Research.RecruitedScaling
