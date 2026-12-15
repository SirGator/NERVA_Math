module

public import Research.AESM.ResourceDynamics
public import Research.Regulation.Stationarity

@[expose] public section

/-! LR-0079. Mandatory demand may be partially covered. Optional
structural changes require the entire payment before execution. -/
namespace Research.Regulation.LocalAccounts

open AESM.ResourceDynamics AESM.StructuralPlasticity

def reserve (cap prior supply base : ℕ) := min cap (prior + supply) - base

def accept (cap prior supply base proposal : ℕ) :=
  if proposal ≤ reserve cap prior supply base then proposal else 0

def remaining (cap prior supply base proposal : ℕ) :=
  reserve cap prior supply base - accept cap prior supply base proposal

theorem approved_iff (cap prior supply base : ℕ) {cost : ℕ} (pos : 0 < cost) :
    accept cap prior supply base cost = cost ↔
      base + cost ≤ cap ∧ base + cost ≤ prior + supply := by
  unfold accept reserve
  split <;> omega

theorem local_balance (cap prior supply base cost : ℕ) :
    remaining cap prior supply base cost + min base (min cap (prior + supply)) +
      accept cap prior supply base cost + (prior + supply - cap) = prior + supply ∧
      remaining cap prior supply base cost ≤ cap := by
  unfold remaining accept reserve
  split <;> omega

/-- The founder's payment includes the child's initial store. The
transfer disappears from the combined balance, but the birth cost remains. -/
theorem funded_birth {cap prior supply base fee seed : ℕ}
    (ok : accept cap prior supply base (fee+seed) = fee+seed) :
    remaining cap prior supply base (fee+seed) + seed +
      min base (min cap (prior + supply)) + fee + (prior + supply - cap) = prior + supply := by
  have h := (local_balance cap prior supply base (fee+seed)).1
  omega

theorem simultaneous_budget {old removed born : Finset ℕ} (live : removed ⊆ old)
    (fresh : Disjoint old born) (cap prior supply base slots : ℕ) {fee : ℕ}
    (pos : 0 < fee) (growth : 0 < born.card) :
    ((renew old removed born).card ≤ slots ∧
      accept cap prior supply base (born.card * fee) = born.card * fee) ↔
    old.card + born.card ≤ slots + removed.card ∧
      base + born.card * fee ≤ cap ∧ base + born.card * fee ≤ prior + supply := by
  rw [local_capacity live fresh,approved_iff cap prior supply base (Nat.mul_pos growth pos)]

theorem stale_approval :
    accept 3 3 0 0 2 = 2 ∧ accept 3 3 0 0 2 + accept 3 3 0 0 2 > 3 ∧
      accept 3 (remaining 3 3 0 0 2) 0 0 2 = 0 := by decide

end Research.Regulation.LocalAccounts
