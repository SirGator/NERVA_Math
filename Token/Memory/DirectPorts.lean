import Token.Memory.FixedInput
import Token.Memory.IntegratedOutput
import Token.Scaling.TrainingBudget
import Token.Stability.Attention

/-!
# H101 · Direct token ports

Two disjoint populations use the same token indexing. An output coordinate
is the activity of its designated neuron. External probability observations
have no state, learned projection or token-specific bias.
-/

namespace NERVA.Token.DirectPorts

open ContinuousDynamics IntegratedOutput PhaseBudget

noncomputable section

variable {V N H : Type}

/-- Left IDs are input neurons, right IDs are output neurons. -/
structure Wiring (V N : Type) where
  port : (V ⊕ V) ↪ N
  active : Finset N
  assigned : ∀ p, port p ∈ active
  edges : Finset (N × N)

namespace Wiring

variable (w : Wiring V N)

theorem port_budget [Fintype V] : 2 * Fintype.card V ≤ w.active.card := by
  let assigned : (V ⊕ V) ↪ ↥w.active :=
    ⟨fun p => ⟨w.port p, w.assigned p⟩, fun _ _ e => w.port.injective (congrArg Subtype.val e)⟩
  simpa [two_mul] using Fintype.card_le_of_embedding assigned

def outputs (cells : Activity N) : Activity V := fun i => cells (w.port (.inr i))

variable [DecidableEq N]

def pulse (v : V) : Activity N := (9/10 : ℝ) • FixedInput.oneHot (w.port (.inl v))

theorem input_only (v : V) :
    w.pulse v (w.port (.inl v)) = 9/10 ∧ w.outputs (w.pulse v) = 0 := by
  constructor
  · simp [pulse, FixedInput.oneHot]
  · funext i
    simp [outputs, pulse, FixedInput.oneHot, w.port.injective.eq_iff]

/-- Growth activates relay IDs in a common address space. Pruning removes
edges. Any separate edit budget must be enforced when proposing the changes. -/
def evolve (windows : Windows) (early : ℕ → Bool)
    (relays : ℕ → Finset N) (grow prune : ℕ → Finset (N × N)) : ℕ → Wiring V N
  | 0 => w
  | t+1 =>
    let old := evolve windows early relays grow prune t
    match rank (schedule windows early t) with
    | 0 => { old with
        active := old.active ∪ relays t
        assigned := fun p => Finset.mem_union.mpr (.inl (old.assigned p))
        edges := (old.edges ∪ grow t) \ prune t }
    | 1 => { old with edges := old.edges \ prune t }
    | _ => old

theorem stable_ports (windows : Windows) (early : ℕ → Bool)
    (relays : ℕ → Finset N) (grow prune : ℕ → Finset (N × N)) (t : ℕ) :
    let series := w.evolve windows early relays grow prune
    (series t).port = w.port ∧
      (windows.development + windows.consolidation ≤ t → series (t+1) = series t) := by
  constructor
  · induction t with
    | zero => rfl
    | succ t ih => simp only [evolve]; split <;> exact ih
  · intro terminal
    simp [evolve, fine_tuning windows early terminal, rank]

end Wiring

section Readout

variable [Fintype V]

def probability (T : ℝ) (o : Activity V) : Activity V :=
  maskedSoftmax Finset.univ (fun j => o j / T)

theorem ranking {T : ℝ} (pos : 0 < T) (o : Activity V) (i j : V) :
    probability T o i ≤ probability T o j ↔ o i ≤ o j := by
  have den : 0 < ∑ k, Real.exp (o k / T) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨i, Finset.mem_univ _⟩
  exact (div_le_div_iff_of_pos_right den).trans
    (Real.exp_le_exp.trans (div_le_div_iff_of_pos_right pos))

/-- The selected coordinate can exceed any other by at most 2 before scaling.
The denominator retains all other vocabulary entries. -/
theorem confidence {T : ℝ} (pos : 0 < T) (o : Activity V)
    (bounded : ∀ j, |o j| ≤ 1) (i : V) :
    probability T o i ≤ 1 / (1 + ((Fintype.card V - 1 : ℕ) : ℝ) * Real.exp (-2/T)) := by
  classical
  let score := fun j => o j / T
  have bound (j : V) : Real.exp (-2/T) ≤ Real.exp (score j + -score i) := by
    apply Real.exp_le_exp.mpr
    simp only [score, ← sub_eq_add_neg, ← sub_div]
    exact (div_le_div_iff_of_pos_right pos).mpr
      (by linarith [(abs_le.mp (bounded i)).2, (abs_le.mp (bounded j)).1])
  change maskedSoftmax Finset.univ score i ≤ _
  rw [← maskedSoftmax_shift _ _ (-score i), maskedSoftmax,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_neg_cancel, Real.exp_zero]
  apply one_div_le_one_div_of_le (by positivity)
  have tail := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => bound j)
  simpa [Finset.card_erase_of_mem] using add_le_add_right tail 1

/-- An explicit decimal ceiling for 32,768 output neurons at T = 1/8. -/
theorem tanh_ceiling (size : Fintype.card V = 32768) (z : Activity V) (i : V) :
    probability (1/8) (fun j => Real.tanh (z j)) i < 0.996327 := by
  refine lt_of_le_of_lt (confidence (by norm_num) _ (fun j => (Real.abs_tanh_lt_one _).le) i) ?_
  have upper : Real.exp 16 < (2.7182818286 : ℝ) ^ 16 := by
    rw [show (16 : ℝ) = (16 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide)
  rw [size, show (-2 / (1/8) : ℝ) = -16 by norm_num, Real.exp_neg]
  norm_num
  field_simp
  linarith

end Readout

section Stream

variable [Fintype V] [Fintype N] (m : Network H (Activity N) N) (w : Wiring V N) (T : ℝ)

/-- N indexes the full neuron pool. H includes any further dynamical state.
Only the designated output neurons take part in the normalization. -/
def stream : System (H × Activity N) (Activity N) (Activity V) :=
  m.observe (probability T ∘ w.outputs)

/-- The drive x may be zero. A silent tick still advances the network. -/
theorem ticks (x : Activity N) (n : ℕ) (s : H × Activity N) (rest : List (Event (Activity N))) :
    (stream m w T).run s (List.replicate n (.tick x) ++ rest) =
    (stream m w T).run ((fun z => m.step z x)^[n] s) rest := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, Function.iterate_succ_apply]
    exact ih _

def token [DecidableEq N] (v : V) : List (Event (Activity N)) :=
  List.replicate 4 (.tick (w.pulse v)) ++ [.observe]

/-- The fourth tick supplies the observation and the entire continuation state. -/
theorem token_continuation [DecidableEq N] (v : V)
    (s : H × Activity N) (rest : List (Event (Activity N))) :
    let next := (fun z => m.step z (w.pulse v))^[4] s
    let tail := (stream m w T).run next rest
    (stream m w T).run s (token w v ++ rest) =
      (tail.1, probability T (w.outputs next.2) :: tail.2) := by
  simp only [token, List.append_assoc, ticks]
  rfl

end Stream
end
end NERVA.Token.DirectPorts
