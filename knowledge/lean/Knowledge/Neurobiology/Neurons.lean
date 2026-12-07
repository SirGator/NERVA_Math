import Mathlib

/-!
# LIF neurons, dendritic compartments and inhibition

Sources / inspiration: NERVA-CORE, DENDRITES, ENGRAM, INHIBITION.
Draft v0.1: no Lean build performed. Theorem bodies are unverified proof attempts.
Definitions ending in Claim, Hypothesis, Target or Problem are propositions, not established results.
-/

namespace Knowledge.Neurobiology.Neurons

structure LIF where
  voltage : ℝ
  reset : ℝ
  threshold : ℝ
  leak : ℝ

def integrate (n : LIF) (input : ℝ) : ℝ := n.leak*n.voltage + input

def fires (n : LIF) (input : ℝ) : Prop := n.threshold ≤ integrate n input

noncomputable def advance (n : LIF) (input : ℝ) : LIF :=
  if fires n input then {n with voltage := n.reset} else {n with voltage := integrate n input}

def synapticDrive [Fintype I] (w x : I → ℝ) : ℝ := ∑ i, w i * x i

def compartmentDrive [Fintype I] (w x : I → ℝ) (mask : I → ℝ) : ℝ := ∑ i, mask i*w i*x i

def inhibitoryBalance (exc inh bias : ℝ) : ℝ := exc-inh+bias

theorem equal_total_drive_equal_integration (n : LIF) (a b : ℝ) (h : a = b) : integrate n a = integrate n b := by rw [h]

theorem inhibition_decreases_drive (e i₁ i₂ b : ℝ) (h : i₁ ≤ i₂) : inhibitoryBalance e i₂ b ≤ inhibitoryBalance e i₁ b := by unfold inhibitoryBalance; linarith

theorem subthreshold_no_fire (n : LIF) (input : ℝ) (h : integrate n input < n.threshold) : ¬ fires n input := not_le.mpr h

theorem suprathreshold_fire (n : LIF) (input : ℝ) (h : n.threshold ≤ integrate n input) : fires n input := h

theorem reset_below_threshold (n : LIF) (input : ℝ) (hr : n.reset < n.threshold) (hf : fires n input) : (advance n input).voltage < n.threshold := by
  simp [advance,hf,hr]

def DendriticIsolation (drive : (I → ℝ) → ℝ) (i : I) : Prop :=
  ∀ x y, (∀ j, j ≠ i → x j = y j) → drive x = drive y

def ExcitabilityAllocationHypothesis (excitability allocation : I → ℝ) : Prop :=
  ∀ i j, excitability i < excitability j → allocation i ≤ allocation j

def SparseActivityTarget [Fintype I] (active : Finset I) (budget : ℕ) : Prop := active.card ≤ budget

end Knowledge.Neurobiology.Neurons
