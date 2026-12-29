import NERVA.Dynamics.SlowCell

/-!
# Order carried by an isolated input cell

Specialize the slow path to three ticks of constant current per token
and unit steady-state gain. With inputs coupled after one transposition,
the shared suffix can be arbitrary. The observable cell activity, other
cells and short-term synaptic changes may still distinguish both orders.
-/
namespace NERVA.Token.SlowInput
open NERVA.Dynamics.SlowCell
noncomputable section

def ticks (zs : List ℝ) : List ℝ := zs.flatMap fun a => [a,a,a]

theorem three (ρ s : ℝ) (zs : List ℝ) :
    run ρ (1-ρ) s (ticks zs) = run (ρ^3) (1-ρ^3) s zs := by
  induction zs generalizing s with
  | nil => rfl
  | cons a zs ih =>
    change run ρ (1-ρ)
      (next ρ (1-ρ) a (next ρ (1-ρ) a (next ρ (1-ρ) a s))) (ticks zs) =
      run (ρ^3) (1-ρ^3) (next (ρ^3) (1-ρ^3) a s) zs
    rw [ih]
    congr 1
    unfold next
    ring

/-- At fixed normalized gain, a single scalar slow path can recover
less than one part in a thousand of the swapped input contrast here. -/
theorem after64 {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (s a b : ℝ)
    (zs : List ℝ) (n : zs.length = 64) :
    |run ρ (1-ρ) s (ticks (a::b::zs)) - run ρ (1-ρ) s (ticks (b::a::zs))| ≤
      |b-a| / 1089 := by
  rw [three, three]
  have h := swap_bound (pow_nonneg lo 3) (pow_le_one₀ lo hi) s a b zs 32 n
  norm_num at h
  exact h

end
end NERVA.Token.SlowInput
