module

public import Mathlib

@[expose] public section

/-! LR-0074 · NSCRD. Local dwell policy, finite population and nonrefundable versus reusable resources. -/
namespace Research.Scaling.Growth

def eligible (load : ℕ → ℕ) (start duration threshold : ℕ) :=
  ∀ i < duration, threshold < load (start+i)

theorem hysteresis (load : ℕ → ℕ) {start duration hi lo : ℕ}
    (ordered : lo < hi) (waited : 0 < duration) (h : eligible load start duration hi) :
    ¬ ∀ i < duration, load (start+i) < lo := by
  intro low
  exact (not_lt_of_ge (ordered.trans (h 0 waited)).le) (low 0 waited)

theorem fresh (cells : Finset ℕ) {id cap : ℕ} (unused : id ∉ cells) (room : cells.card < cap) :
    (insert id cells).card = cells.card+1 ∧ (insert id cells).card ≤ cap := by
  rw [Finset.card_insert_of_notMem unused]
  exact ⟨rfl,room⟩

theorem reroute {n : ℕ} (links : Fin n → ℕ) (k : Fin n) (dst : ℕ) :
    (Function.update links k dst) k = dst ∧
    ∀ j, j ≠ k → (Function.update links k dst) j = links j :=
  ⟨Function.update_self .., fun _ h => Function.update_of_ne h ..⟩

theorem prune (links : Finset ℕ) (k : ℕ) (used : k ∈ links) :
    (links.erase k).card + 1 = links.card := Finset.card_erase_add_one used

theorem budget {events cost limit : ℕ} (bill : Fin events → ℕ) (positive : 0 < cost)
    (floorCost : ∀ i, cost ≤ bill i) (paid : ∑ i, bill i ≤ limit) : events ≤ limit / cost := by
  rw [Nat.le_div_iff_mul_le positive]
  exact le_trans (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => floorCost i)) paid

theorem plateau (m : ℕ → ℕ) (mono : Monotone m) (bound : ℕ) (cap : ∀ n, m n ≤ bound) :
    ∃ n, ∀ k ≥ n, m k = m n := by
  have finite : (Set.range m).Finite :=
    (Set.finite_Iic bound).subset (by rintro _ ⟨n,rfl⟩; exact cap n)
  obtain ⟨x, ⟨i,rfl⟩, h⟩ := Set.exists_max_image (Set.range m) id finite (Set.range_nonempty _)
  exact ⟨i,fun k le => le_antisymm (h (m k) (Set.mem_range_self k)) (mono le)⟩

def reusable (t : ℕ) := t%2

theorem refund_cycle (t : ℕ) :
    reusable t ≤ 1 ∧ reusable (t+1) ≠ reusable t ∧
    reusable (2*t) = 0 ∧ reusable (2*t+1) = 1 := by unfold reusable; omega

end Research.Scaling.Growth
