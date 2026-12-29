module

public import NERVA.Dynamics.CellUpdate

/-!
# A second continuous state in the presence of the activity gate

The slow branch is driven by the current before adding the intrinsic
bias. A change of history in a network can alter the following currents.
The equal-current results below isolate the direct path through this
branch and make no contraction assumption on the network.
-/

@[expose] public section

namespace NERVA.Dynamics.SlowCell
open CellUpdate
noncomputable section

def next (ρ β z s : ℝ) := ρ*s + β*z

def active (r a c m b ρ β γ z x s : ℝ) :=
  step r a c m (b + γ * next ρ β z s) z x

theorem bounded (r a c m b ρ β γ z s : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    |active r a c m b ρ β γ z x s| ≤ 1 :=
  CellUpdate.bounded _ _ _ _ _ _ hx

/-- Two incoming adjoints, for the observed activity and next slow state.
Gate derivatives use the raw current. Only the candidate receives the
new slow state's contribution. -/
theorem pullback {r a c m b ρ β γ z x s : ℝ → ℝ}
    {dr da dc dm db dρ dβ dγ dz dx ds t : ℝ}
    (hr : HasDerivAt r dr t) (ha : HasDerivAt a da t) (hc : HasDerivAt c dc t)
    (hm : HasDerivAt m dm t) (hb : HasDerivAt b db t)
    (hρ : HasDerivAt ρ dρ t) (hβ : HasDerivAt β dβ t) (hγ : HasDerivAt γ dγ t)
    (hz : HasDerivAt z dz t) (hx : HasDerivAt x dx t) (hs : HasDerivAt s ds t)
    (d e : ℝ) :
    let l := next (ρ t) (β t) (z t) (s t)
    let u := fraction (r t) (a t) (c t) (z t) (x t)
    let v := candidate (m t) (b t + γ t * l) (z t) (x t)
    let q := d*u*(1-v^2)
    let p := d*(v-x t)*u*(1-u)
    let w := e + q*γ t
    HasDerivAt (fun i =>
      d * active (r i) (a i) (c i) (m i) (b i) (ρ i) (β i) (γ i) (z i) (x i) (s i) +
      e * next (ρ i) (β i) (z i) (s i))
      ((d*(1-u) + q*m t + p*r t)*dx + (w*ρ t)*ds + (q + p*a t + w*β t)*dz +
       (q*x t)*dm + q*db + (p*x t)*dr + (p*z t)*da + p*dc +
       (w*s t)*dρ + (w*z t)*dβ + (q*l)*dγ) t := by
  have hn := (hρ.mul hs).add (hβ.mul hz)
  have hy := CellUpdate.pullback hr ha hc hm (hb.add (hγ.mul hn)) hz hx d
  dsimp only [active, next]
  convert hy.add (hn.const_mul e) using 1
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

/-- A normalized leak keeps the slow state in the same interval as
the driving current. -/
theorem normalized {ρ z s B : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (hs : |s| ≤ B) (hz : |z| ≤ B) : |next ρ (1-ρ) z s| ≤ B := by
  unfold next
  apply le_trans (abs_add_le ..)
  rw [abs_mul, abs_mul, abs_of_nonneg lo, abs_of_nonneg (sub_nonneg.mpr hi)]
  linarith [mul_le_mul_of_nonneg_left hs lo, mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hi)]

def run (ρ β : ℝ) (s : ℝ) (zs : List ℝ) :=
  zs.foldl (fun w z => next ρ β z w) s

theorem equal_tail (ρ β s t : ℝ) (zs : List ℝ) :
    run ρ β s zs - run ρ β t zs = ρ ^ zs.length * (s-t) := by
  induction zs generalizing s t with
  | nil => simp [run]
  | cons z zs ih =>
    change run ρ β (next ρ β z s) zs - run ρ β (next ρ β z t) zs = _
    rw [ih, List.length_cons, pow_succ]
    unfold next
    ring

/-- Two neighboring currents in opposite order. -/
theorem swap (ρ β s a b : ℝ) (zs : List ℝ) :
    run ρ β s (a :: b :: zs) - run ρ β s (b :: a :: zs) =
      ρ ^ zs.length * β * (1-ρ) * (b-a) := by
  change run ρ β (next ρ β b (next ρ β a s)) zs -
    run ρ β (next ρ β a (next ρ β b s)) zs = _
  rw [equal_tail]
  unfold next
  ring

private theorem impulse {ρ : ℝ} (lo : 0 ≤ ρ) (k : ℕ) :
    ((k:ℝ)+1) * (ρ^k * (1-ρ)) + ρ^(k+1) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := mul_nonneg (show 0 ≤ ((k:ℝ)+1) * ρ^k by positivity) (sq_nonneg (1-ρ))
    push_cast
    rw [pow_succ ρ (k+1), pow_succ ρ k] at *
    linarith

/-- The isolated normalized state has a uniform inverse-square bound
on order sensitivity after 2k further ticks, even when retention can
be chosen as a function of k. -/
theorem swap_bound {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (s a b : ℝ)
    (zs : List ℝ) (k : ℕ) (n : zs.length = k+k) :
    |run ρ (1-ρ) s (a::b::zs) - run ρ (1-ρ) s (b::a::zs)| ≤
      |b-a| / ((k:ℝ)+1)^2 := by
  rw [swap, n, pow_add, abs_mul, abs_of_nonneg
    (show 0 ≤ ρ^k * ρ^k * (1-ρ) * (1-ρ) by
      have := sub_nonneg.mpr hi
      positivity)]
  have h := impulse lo k
  have hp : 0 ≤ ((k:ℝ)+1) * (ρ^k * (1-ρ)) := by
    have := sub_nonneg.mpr hi
    positivity
  have one : ((k:ℝ)+1) * (ρ^k * (1-ρ)) ≤ 1 :=
    le_trans (le_add_of_nonneg_right (pow_nonneg lo (k+1))) h
  have sq := mul_le_mul one one hp zero_le_one
  apply (le_div_iff₀ (by positivity)).mpr
  linarith [mul_le_mul_of_nonneg_right sq (abs_nonneg (b-a))]

end
end NERVA.Dynamics.SlowCell
