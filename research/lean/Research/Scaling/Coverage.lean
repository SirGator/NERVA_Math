module

public import Mathlib
public import Research.Scaling.Foundations

@[expose] public section

/-! LR-0074 · NSCRD. A separate incidence ID for every contact, including parallel copies. -/
namespace Research.Scaling.Coverage

open Finset
def degree {s p : ℕ} (f : Fin s → Fin p) (x : Fin p) := (univ.filter (fun e => f e = x)).card

theorem counted {s p : ℕ} (f : Fin s → Fin p) : ∑ x, degree f x = s := by
  simpa [degree] using sum_fiberwise univ f (fun _ => (1:ℕ))

theorem heterogeneous {p n s : ℕ} (src : Fin s → Fin p) (dst : Fin s → Fin n)
    (needs : Fin p → ℕ) (caps : Fin n → ℕ)
    (h : ∀ i, needs i ≤ degree src i) (g : ∀ i, degree dst i ≤ caps i) :
    (∑ i, needs i) ≤ s ∧ s ≤ ∑ i, caps i := by
  exact ⟨(sum_le_sum (fun i _ => h i)).trans_eq (counted src),
    (counted dst).symm.trans_le (sum_le_sum (fun i _ => g i))⟩

theorem direct {p n s k d : ℕ} (src : Fin s → Fin p) (dst : Fin s → Fin n)
    (need : ∀ i, k ≤ degree src i) (cap : ∀ i, degree dst i ≤ d) :
    p*k ≤ s ∧ s ≤ n*d := by
  simpa using heterogeneous src dst (fun _ => k) (fun _ => d) need cap

theorem target_floor {p n s k d : ℕ} (src : Fin s → Fin p) (dst : Fin s → Fin n)
    (need : ∀ i, k ≤ degree src i) (cap : ∀ i, degree dst i ≤ d) (hd : 0 < d) :
    (p*k) ⌈/⌉ d ≤ n := by
  obtain ⟨u,v⟩ := direct src dst need cap
  rw [ceilDiv_le_iff_le_mul hd, mul_comm d]
  exact u.trans v

theorem multiplex {a n k d slots : ℕ} (usage : Fin slots → ℕ)
    (service : a*k ≤ ∑ t, usage t) (limit : ∀ t, usage t ≤ n*d) :
    a*k ≤ slots*(n*d) := by
  exact service.trans (by simpa using sum_le_sum (s := univ) (fun t _ => limit t))

end Research.Scaling.Coverage
