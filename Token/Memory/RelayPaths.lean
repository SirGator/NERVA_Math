import Token.Memory.DirectPorts

/-!
# H102 · Parallel relays and routed inputs

The relation records enabled amplitude edges on persistent neuron IDs.
It ignores weights, delays, inhibition and activity. A budget is an
upper bound on the number of directed edges in the path.
-/

namespace NERVA.Token.RelayPaths

variable {N : Type}

abbrev Edges (N : Type) := N → N → Prop

inductive Within (E : Edges N) (s : N) : ℕ → N → Prop where
  | start : Within E s 0 s
  | pad {k x} : Within E s k x → Within E s (k+1) x
  | step {k x y} : Within E s k x → E x y → Within E s (k+1) y

variable {E F : Edges N} {s t u v r : N} {k : ℕ}

theorem reachable_iff : Relation.ReflTransGen E s t ↔ ∃ n, Within E s n t := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨0, .start⟩
    | tail _ edge ih =>
      obtain ⟨n, p⟩ := ih
      exact ⟨n+1, p.step edge⟩
  · rintro ⟨n, path⟩
    induction path with
    | start => exact .refl
    | pad _ ih => exact ih
    | step _ edge ih => exact ih.tail edge

private theorem project (f : N → N) (maps : ∀ a b, F a b → f a = f b ∨ E (f a) (f b))
    (p : Within F s k t) : Within E (f s) k (f t) := by
  induction p with
  | start => exact .start
  | pad _ ih => exact ih.pad
  | step _ edge ih =>
    rcases maps _ _ edge with same | hop
    · rw [← same]
      exact ih.pad
    · exact ih.step hop

/-- The selected edge u → v remains in the growth plan. -/
def parallel (E : Edges N) (u v r a b : N) : Prop :=
  E a b ∨ (a = u ∧ b = r) ∨ (a = r ∧ b = v)

def Fresh (E : Edges N) (r : N) : Prop :=
  ∀ a b, E a b → a ≠ r ∧ b ≠ r

/-- A batch may also drop arbitrary old edges. Protected endpoints cannot be
the new relay. A batch without a birth is just a subgraph operation. -/
inductive Edit (s t : N) (E F : Edges N) : Prop where
  | prune (sub : F ≤ E)
  | birth (u v r : N) (old : E u v) (fresh : Fresh E r) (src : s ≠ r) (dst : t ≠ r)
      (sub : F ≤ parallel E u v r)

/-- Collapse r onto u. Each surviving hop maps to one old hop or no hop. -/
theorem Edit.no_shortcut (edit : Edit s t E F) (path : Within F s k t) :
    Within E s k t := by
  classical
  cases edit with
  | prune sub => exact project id (fun a b h => .inr (sub a b h)) path
  | birth u v r old fresh src dst sub =>
    let f := fun a => if a = r then u else a
    have maps (a b : N) (e : F a b) : f a = f b ∨ E (f a) (f b) := by
      rcases sub a b e with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right
        simpa [f, (fresh a b h).1, (fresh a b h).2] using h
      · left
        simp [f]
      · right
        simpa [f, (fresh _ _ old).2] using old
    simpa [f, src, dst] using project f maps path

/-- Growth alone preserves every upper bound on the shortest path length. -/
theorem parallel_iff (old : E u v) (fresh : Fresh E r) (src : s ≠ r) (dst : t ≠ r) :
    Within (parallel E u v r) s k t ↔ Within E s k t := by
  constructor
  · exact (Edit.birth u v r old fresh src dst le_rfl).no_shortcut
  · exact project id (fun _ _ h => .inr (.inl h))

theorem no_shorter_paths (graphs : ℕ → Edges N)
    (edits : ∀ n, Edit s t (graphs n) (graphs (n+1))) (n : ℕ)
    (path : Within (graphs n) s k t) : Within (graphs 0) s k t := by
  induction n with
  | zero => exact path
  | succ n ih => exact ih ((edits n).no_shortcut path)

/-- Repeated growth and pruning cannot connect previously disconnected ports. -/
theorem no_new_reachability (graphs : ℕ → Edges N)
    (edits : ∀ n, Edit s t (graphs n) (graphs (n+1))) (n : ℕ)
    (reached : Relation.ReflTransGen (graphs n) s t) :
    Relation.ReflTransGen (graphs 0) s t := by
  obtain ⟨hops, path⟩ := reachable_iff.mp reached
  exact reachable_iff.mpr ⟨hops, no_shorter_paths graphs edits n path⟩

/-- In the routed control, each input has a dedicated ideal unit relay with
edges to every output. A strictly positive linear fan-in can express all target
columns at once. The construction assumes static activity. -/
theorem routed_reference {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]
    (p : Matrix O I ℝ) (mass : ∀ i, ∑ j, p j i = 1)
    (range : ∀ j i, 0.04 ≤ p j i ∧ p j i ≤ 0.40) :
    ∃ W : Matrix O I ℝ, (∀ j i, 0 < W j i ∧ W j i < 3/8) ∧
      ∀ i, DirectPorts.probability (1/8) (W.mulVec (FixedInput.oneHot i)) = p.col i := by
  let W := Matrix.of fun j i => Real.log (50 * p j i) / 8
  have lower (j i) : 1 < 50 * p j i := by linarith [(range j i).1]
  refine ⟨W, ?_, ?_⟩
  · have upper : (20 : ℝ) < Real.exp 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact lt_trans (by norm_num : (20 : ℝ) < 2.7182818283 ^ 3)
        (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide))
    intro j i
    change 0 < Real.log (50 * p j i) / 8 ∧ Real.log (50 * p j i) / 8 < 3/8
    refine ⟨div_pos (Real.log_pos (lower j i)) (by norm_num), ?_⟩
    apply (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 8)).mpr
    apply (Real.log_lt_iff_lt_exp (zero_lt_one.trans (lower j i))).mpr
    exact lt_of_le_of_lt (by linarith [(range j i).2]) upper
  · intro i
    rw [FixedInput.oneHot, Matrix.mulVec_single_one]
    have weight (j) : Real.exp (W.col i j / (1/8)) = 50 * p j i := by
      change Real.exp (Real.log (50 * p j i) / 8 / (1/8)) = _
      rw [show Real.log (50 * p j i) / 8 / (1/8) = Real.log (50 * p j i) by ring]
      exact Real.exp_log (zero_lt_one.trans (lower j i))
    funext j
    simp only [DirectPorts.probability, maskedSoftmax, weight, ← Finset.mul_sum, mass]
    change (50 * p j i) / (50 * 1) = p j i
    ring

end NERVA.Token.RelayPaths
