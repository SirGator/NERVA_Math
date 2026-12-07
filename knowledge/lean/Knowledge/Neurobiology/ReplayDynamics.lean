import Mathlib

/-!
# Offline reactivation, decay and gated reinforcement

Sources / inspiration: REPLAY, BENNA, CLS.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Neurobiology.ReplayDynamics

def replayStep (ρ κ trace replay : ℝ) : ℝ := ρ*trace+κ*replay
noncomputable def replayRequired (ρ κ trace target : ℝ) : ℝ := (target-ρ*trace)/κ
def gatedReplay (openGate : Bool) (ρ κ x r : ℝ) : ℝ := replayStep ρ κ x (if openGate then r else 0)
def ReplaySchedule (n : ℕ) := Fin n → ℝ

theorem no_replay_decay (ρ κ x : ℝ) : replayStep ρ κ x 0 = ρ*x := by simp [replayStep]
theorem closed_gate_decay (ρ κ x r : ℝ) : gatedReplay false ρ κ x r = ρ*x := by simp [gatedReplay,no_replay_decay]
theorem replay_target (ρ κ x target : ℝ) (h : κ ≠ 0) : replayStep ρ κ x (replayRequired ρ κ x target) = target := by unfold replayStep replayRequired; field_simp [h] <;> ring
theorem replay_prevents_decay (ρ κ x r : ℝ) (h : (1-ρ)*x ≤ κ*r) : x ≤ replayStep ρ κ x r := by unfold replayStep; linarith
theorem replay_excess (ρ κ x a b : ℝ) : replayStep ρ κ x a-replayStep ρ κ x b = κ*(a-b) := by unfold replayStep; ring
def EndogenousReplayTarget (state : S) (generator : S → List U) (history : List U) : Prop := generator state = history
def ReplaySelectivityProblem (a b : ℝ) (δ : ℝ) : Prop := b+δ ≤ a

end Knowledge.Neurobiology.ReplayDynamics
