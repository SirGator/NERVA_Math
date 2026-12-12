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

end Research.Motor
