module

public import Mathlib
public import Research.Scaling.Locality

@[expose] public section

/-! LR-0075. Time is measured in integer microseconds relative to the cue.
The primary window excludes the image instant. -/
namespace Research.Temporal.Access

open Research.Scaling.Locality

variable {V : Type*}
variable (edge : V → V → ℕ → ℕ → Prop) (source : V → Prop)

/-- Static union of the edges. This forgets emission times, hence is only a
necessary condition for temporal influence. -/
inductive Route : V → ℕ → Prop
  | start {v} : source v → Route v 0
  | step {u v n t d} : Route u n → edge u v t d → Route v (n+1)

theorem hop_bound {d : ℕ} (floorDelay : ∀ u v t δ, edge u v t δ → d ≤ δ)
    {v t} (reached : Arrival edge source v t) :
    ∃ n, Route edge source v n ∧ n*d ≤ t := by
  induction reached with
  | start h => exact ⟨0, .start h, by simp⟩
  | keep _ ih =>
    obtain ⟨n,route,le⟩ := ih
    exact ⟨n,route,by omega⟩
  | send _ link _ ih =>
    obtain ⟨n,route,le⟩ := ih
    exact ⟨n+1,.step route link, by rw [Nat.succ_mul]; exact Nat.add_le_add le (floorDelay _ _ _ _ link)⟩

theorem before_image {d lead : ℕ} (hd : 0 < d)
    (floorDelay : ∀ u v t δ, edge u v t δ → d ≤ δ)
    {v t} (reached : Arrival edge source v t) (early : t < lead) :
    ∃ n, Route edge source v n ∧ n ≤ (lead-1)/d := by
  obtain ⟨n,route,le⟩ := hop_bound edge source floorDelay reached
  exact ⟨n,route,(Nat.le_div_iff_mul_le hd).mpr (by omega)⟩

theorem after_direct_cut {d : ℕ} (floorDelay : ∀ u v t δ, edge u v t δ → d ≤ δ)
    {v : V} (other : ¬ source v)
    (cut : ∀ u t δ, source u → ¬ edge u v t δ)
    {t} (early : t < 2*d) : ¬ Arrival edge source v t := by
  intro reached
  obtain ⟨n,route,le⟩ := hop_bound edge source floorDelay reached
  have cap : n < 2 := by
    by_contra! h
    exact (not_le_of_gt early) ((Nat.mul_le_mul_right d h).trans le)
  cases route with
  | start h => exact other h
  | step prev link =>
    cases prev with
    | start h => exact cut _ _ _ h link
    | step => omega

def responsive (spike : ℕ → Prop) (lead : ℕ) : Prop := ∃ t < lead, spike t

/-- Pure readout effect on a fixed train. Trajectories with different
training delays need not share this prefix. -/
theorem newly_visible {a b : ℕ} (spike : ℕ → Prop) (silent : ¬ responsive spike a) :
    responsive spike b ↔ ∃ t, a ≤ t ∧ t < b ∧ spike t := by
  constructor
  · rintro ⟨t,lt,h⟩
    exact ⟨t, le_of_not_gt fun pre => silent ⟨t,pre,h⟩,lt,h⟩
  · rintro ⟨t,_,lt,h⟩
    exact ⟨t,lt,h⟩

/-- Refractory duration starts at the early spike. No reset in between. -/
theorem image_blocked {d t lead refractory : ℕ} (earliest : d ≤ t)
    (short : lead < d+refractory) : lead < t+refractory := by omega

end Research.Temporal.Access
