import Research.Model.Discovery

/-! Sufficient conditions for autonomous local probing. The ideal timing
equations are tested separately against the running spiking simulation. -/
namespace Research.Motor

-- One spike per distinct outcome. A fixed sub-slot breaks ties.
def latency (capacity outcomes offset : Nat) : Nat :=
  10 + offset + 6 * (capacity - outcomes)

theorem earlier (cap a b i j : Nat) (hi : i < 6)
    (more : min cap b < min cap a) :
    latency cap a i < latency cap b j := by
  unfold latency
  omega

theorem maximal {X : Type} (outcomes offset : X → Nat)
    (cap : Nat) (bounded : ∀ x, offset x < 6) (winner : X)
    (first : ∀ x, latency cap (outcomes winner) (offset winner) ≤
                  latency cap (outcomes x) (offset x)) (x : X) :
    min cap (outcomes x) ≤ min cap (outcomes winner) := by
  by_contra! h
  exact (first x).not_gt (earlier _ _ _ _ _ (bounded x) h)

-- Clipping at two is already sufficient to ensure that a possible
-- informative single-step query beats every uninformative one.
theorem informative {X : Type} (outcomes offset : X → Nat)
    (cap : Nat) (hc : 2 ≤ cap) (bounded : ∀ x, offset x < 6) (winner : X)
    (first : ∀ x, latency cap (outcomes winner) (offset winner) ≤
                  latency cap (outcomes x) (offset x))
    (x : X) (choice : 2 ≤ outcomes x) : 2 ≤ outcomes winner := by
  have := maximal outcomes offset cap bounded winner first x
  omega

theorem disconnected (outcomes offset : Nat) :
    latency 0 outcomes offset = 10 + offset := by simp [latency]

-- If a viable model represents the world and all viable models predict the
-- same next state, advancing without a sensor call preserves the true state.
theorem silent_step {H State : Type} (live : H → Prop) (predict : H → State)
    (truth chosen : H) (ht : live truth) (hc : live chosen)
    (same : ∀ a b, live a → live b → predict a = predict b) :
    predict chosen = predict truth := same _ _ hc ht

-- Periods p and q need not be equal or coprime. Agreement on p + q
-- positions suffices for agreement forever, including at a phase boundary.
theorem extend_agreement {A : Type} (a b : Nat → A) (p q : Nat)
    (hp : 0 < p) (hq : 0 < q)
    (pa : ∀ i, a (i + p) = a i) (pb : ∀ i, b (i + q) = b i)
    (initial : ∀ i < p + q, a i = b i) (i : Nat) : a i = b i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases small : i < p + q
    · exact initial i small
    calc
      a i = a (i - p) := by simpa [Nat.sub_add_cancel (by omega : p ≤ i)] using pa (i - p)
      _ = b (i - p) := ih _ (by omega)
      _ = b (i - p - q) := by
        simpa [Nat.sub_add_cancel (by omega : q ≤ i - p)] using pb (i - p - q)
      _ = a (i - p - q) := (ih _ (by omega)).symm
      _ = a (i - q) := by
        rw [← pa (i - p - q), show i - p - q + p = i - q by omega]
      _ = b (i - q) := ih _ (by omega)
      _ = b i := by simpa [Nat.sub_add_cancel (by omega : q ≤ i)] using (pb (i - q)).symm

theorem twelve {A : Type} (a b : Nat → A) (p q : Nat)
    (hp : 1 ≤ p ∧ p ≤ 6) (hq : 1 ≤ q ∧ q ≤ 6)
    (pa : ∀ i, a (i + p) = a i) (pb : ∀ i, b (i + q) = b i)
    (initial : ∀ i < 12, a i = b i) : ∀ i, a i = b i :=
  extend_agreement a b p q hp.1 hq.1 pa pb (fun i hi => initial i (by omega))

-- In recurrent mode we remove the last two staircase pulses.
theorem threshold (cap outcomes : Nat) (hc : 2 ≤ cap) :
    cap - outcomes ≤ cap - 2 ↔ 2 ≤ outcomes := by omega

variable {State Input : Type}

def reachable (edge : Nat → State → Input → State → Prop) (start : State) :
    Nat → State → Prop
  | 0, s => s = start
  | n+1, t => ∃ s, reachable edge start n s ∧ ∃ x, edge n s x t

def execute (step : Nat → State → Input → State) (start : State)
    (xs : List Input) : Nat × State :=
  xs.foldl (fun (t, s) x => (t+1, step t s x)) (0, start)

-- Until the first disagreement, every propagated activation has a concrete
-- input witness. Conversely, no state reachable by an input is omitted.
theorem propagation (edge : Nat → State → Input → State → Prop)
    (step : Nat → State → Input → State) (start : State) (n : Nat)
    (agreement : ∀ i < n, ∀ s, reachable edge start i s →
      ∀ x t, edge i s x t ↔ step i s x = t) :
    (∀ s, reachable edge start n s → ∃ xs, xs.length = n ∧ execute step start xs = (n, s)) ∧
    (∀ xs : List Input, xs.length = n →
      ∃ s, reachable edge start n s ∧ execute step start xs = (n, s)) := by
  induction n with
  | zero =>
    constructor
    · intro s hs
      exact ⟨[], rfl, by rw [show s = start from hs]; rfl⟩
    · intro xs hx
      exact ⟨start, rfl, by rw [List.eq_nil_of_length_eq_zero hx]; rfl⟩
  | succ n ih =>
    obtain ⟨witness, complete⟩ := ih (fun i hi => agreement i (by omega))
    have extend (xs : List Input) (s : State) (h : execute step start xs = (n, s))
        (x : Input) : execute step start (xs ++ [x]) = (n + 1, step n s x) := by
      unfold execute at *
      rw [List.foldl_append, h]
      rfl
    constructor
    · rintro t ⟨s, hs, x, ht⟩
      obtain ⟨xs, len, run⟩ := witness s hs
      exact ⟨xs ++ [x], by simp [len], by
        rw [extend xs s run x, (agreement n (by omega) s hs x t).mp ht]⟩
    · intro xs len
      induction xs using List.reverseRecOn with
      | nil => simp at len
      | append_singleton ys x _ =>
        obtain ⟨s, hs, run⟩ := complete ys (by simpa using len)
        exact ⟨step n s x, ⟨s, hs, x, (agreement n (by omega) s hs x _).mpr rfl⟩,
          extend ys s run x⟩

-- Two of the eight operators select one of their arguments. The claim is
-- independent of the other four operations and of the sensory encoding.
theorem distinct_bound (sense : Nat → Nat) (a b c d e f : Nat)
    (outputs : Finset Nat)
    (possible : ∀ v ∈ outputs, v = sense a ∨ v = sense b ∨ v = sense c ∨ v = sense d ∨
       v = sense e ∨ v = sense f ∨ v = sense (max a b) ∨ v = sense (min a b)) :
    outputs.card ≤ 6 := by
  let values := [sense a, sense b, sense c, sense d, sense e, sense f]
  have sub : outputs ⊆ values.toFinset := by
    intro v hv
    have h := possible v hv
    simp only [List.mem_toFinset, values, List.mem_cons, List.not_mem_nil, or_false]
    rw [Nat.max_def, Nat.min_def] at h
    split at h <;> tauto
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le values)

theorem common_delay (cap k i : Nat) (hc : 6 ≤ cap) (hk : k ≤ 6) :
    latency cap k i = latency 6 k i + 6 * (cap - 6) := by
  unfold latency
  omega

theorem same_order (cap a b i j : Nat) (hc : 6 ≤ cap) (ha : a ≤ 6) (hb : b ≤ 6) :
    latency cap a i ≤ latency cap b j ↔ latency 6 a i ≤ latency 6 b j := by
  rw [common_delay _ _ _ hc ha, common_delay _ _ _ hc hb]
  omega

end Research.Motor
