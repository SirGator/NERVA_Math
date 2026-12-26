import Token.Memory.ContinuousDynamics

/-!
# H85 · Context-dependent deterministic generation

The full context state includes pending stimuli and all clocks. A shared
deterministic readout emits a token, then the common encoder supplies its
internal drives. An index refers to a generated token, not an internal tick.
-/

namespace NERVA.Token.ContinuousDynamics.System

variable {Z X Y : Type} (net : System Z X Y) (feedback : Y → List X)

/-- Index zero reads the state immediately after the supplied suffix.
Every later index has already consumed the previously generated token. -/
def beforeToken (z : Z) (suffix : List (Event X)) : ℕ → Z
  | 0 => (net.run z suffix).1
  | n+1 =>
    let s := beforeToken z suffix n
    (feedback (net.read s)).foldl net.advance s

def continuation (z : Z) (suffix : List (Event X)) (n : ℕ) : Y :=
  net.read (net.beforeToken feedback z suffix n)

theorem same_continuation (s t : Z) (suffix : List (Event X))
    (merged : (net.run s suffix).1 = (net.run t suffix).1) :
    net.continuation feedback s suffix = net.continuation feedback t suffix := by
  have equal (n : ℕ) : net.beforeToken feedback s suffix n = net.beforeToken feedback t suffix n := by
    induction n with
    | zero => exact merged
    | succ n ih => simp only [beforeToken, ih]
  exact funext fun n => congrArg net.read (equal n)

/-- External suffix plus only the tokens strictly before n. -/
def history (z : Z) (suffix : List (Event X)) (n : ℕ) : List X :=
  drives suffix ++ (List.range n).flatMap fun i => feedback (net.continuation feedback z suffix i)

variable (s t : Z) (suffix : List (Event X))

/-- Up to the first divergence, both runs follow the same ordered drives.
This does not assume that the states agree. -/
theorem common_history (n : ℕ)
    (same : ∀ i < n, net.continuation feedback s suffix i = net.continuation feedback t suffix i) :
    let xs := net.history feedback s suffix n
    net.beforeToken feedback s suffix n = xs.foldl net.advance s ∧
      net.beforeToken feedback t suffix n = xs.foldl net.advance t := by
  induction n with
  | zero => simp [beforeToken, history, net.final_state]
  | succ n ih =>
    obtain ⟨left, right⟩ := ih fun i hi => same i (Nat.lt_succ_of_lt hi)
    have last := same n (Nat.lt_succ_self n)
    have append : net.history feedback s suffix (n+1) =
        net.history feedback s suffix n ++ feedback (net.continuation feedback s suffix n) := by
      simp [history, List.range_succ]
    simp only [beforeToken, append, List.foldl_append]
    unfold continuation at last ⊢
    rw [← last, left, right]
    exact ⟨rfl, rfl⟩

/-- A change anywhere in the continuation witnesses a readout difference
on identical drives before any differing token can feed back. -/
theorem first_difference
    (changed : net.continuation feedback s suffix ≠ net.continuation feedback t suffix) :
    ∃ n : ℕ, (∀ i < n, net.continuation feedback s suffix i = net.continuation feedback t suffix i) ∧
      let xs := net.history feedback s suffix n
      net.read (xs.foldl net.advance s) ≠ net.read (xs.foldl net.advance t) := by
  classical
  have ex := Function.ne_iff.mp changed
  have same : ∀ i < Nat.find ex,
      net.continuation feedback s suffix i = net.continuation feedback t suffix i :=
    fun _ hi => not_not.mp (Nat.find_min ex hi)
  refine ⟨Nat.find ex, same, ?_⟩
  obtain ⟨left, right⟩ := net.common_history feedback s t suffix _ same
  dsimp only
  rw [← left, ← right]
  exact Nat.find_spec ex

/-- For the two rival tokens, gap is their fixed logit difference.
Opposite decisions with margin γ need at least 2γ of score separation.
The exponent counts common internal ticks, not generated tokens. -/
theorem first_margin [MetricSpace Z] (n : ℕ)
    (same : ∀ i < n, net.continuation feedback s suffix i = net.continuation feedback t suffix i)
    (gap : Z → ℝ) {q L γ : ℝ} (hq : 0 ≤ q) (hL : 0 ≤ L)
    (step : ∀ x, IsContraction q (fun z => net.advance z x))
    (read : ∀ a b, dist (gap a) (gap b) ≤ L * dist a b)
    (win : γ ≤ gap (net.beforeToken feedback s suffix n))
    (lose : gap (net.beforeToken feedback t suffix n) ≤ -γ) :
    2 * γ ≤ L * (q ^ (net.history feedback s suffix n).length * dist s t) := by
  obtain ⟨left, right⟩ := net.common_history feedback s t suffix n same
  rw [left] at win
  rw [right] at lose
  apply le_trans _ (dist_read_foldl_shared_inputs_le (step := net.advance)
    step hq hL read (net.history feedback s suffix n) s t)
  rw [Real.dist_eq]
  exact le_trans (by linarith) (le_abs_self _)

end NERVA.Token.ContinuousDynamics.System
