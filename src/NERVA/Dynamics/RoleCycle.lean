module

public import NERVA.Dynamics.MixedMargin

/-!
# Can a constant preference per output explain the failure of a reversal?

Take four differences of the same two logits, in the same orientation.
The first port must win at the first and fourth corner. A correction at a
port is constant across all four observations and across its neighbours.
These are offline feasibility tests on observations. They neither modify
nor add parameters to the running network.
-/
@[expose] public section

namespace NERVA.Dynamics.RoleCycle

noncomputable section

structure Window where
  lower : ℝ
  upper : ℝ

/-- Admissible differences of constant output shifts for a strict margin m. -/
def window (x y u v m : ℝ) : Window :=
  ⟨m - min x v, -m - max y u⟩

theorem single (x y u v m t : ℝ) :
    (m < x+t ∧ m < -(y+t) ∧ m < -(u+t) ∧ m < v+t) ↔
      (window x y u v m).lower < t ∧ t < (window x y u v m).upper := by
  change _ ↔ m - min x v < t ∧ t < -m - max y u
  rw [sub_lt_comm, lt_min_iff, lt_sub_comm, max_lt_iff]
  constructor
  · rintro ⟨_, _, _, _⟩
    constructor <;> constructor <;> linarith
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem width (x y u v m : ℝ) :
    (window x y u v m).upper - (window x y u v m).lower =
      2 * (MixedMargin.effect x y u v - m) - (|x-v| + |y-u|)/2 := by
  have h := MixedMargin.free_gap x y u v
  unfold window
  dsimp
  linarith

/-- Assign a shift to each vertex, keeping the endpoints fixed.
An internal vertex is shared by the two adjacent comparisons. -/
def path : List Window → ℝ → ℝ → Prop
  | [], p, q => p = q
  | w :: tail, p, q => ∃ s, (w.lower < p - s ∧ p - s < w.upper) ∧ path tail s q

private theorem split_difference {l r a b z : ℝ}
    (hl : l < r) (ha : a < b) (hz : l+a < z) (hu : z < r+b) :
    ∃ t, (l < t ∧ t < r) ∧ (a < z-t ∧ z-t < b) := by
  have gap : max l (z-b) < min r (z-a) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    constructor <;> constructor <;> linarith
  obtain ⟨t, ht, kt⟩ := exists_between gap
  rw [max_lt_iff] at ht
  rw [lt_min_iff] at kt
  exact ⟨t, ⟨ht.1, kt.1⟩, by constructor <;> linarith⟩

private theorem totals (w : Window) (ws : List Window)
    (ok : ∀ i ∈ w :: ws, i.lower < i.upper) :
    ((w :: ws).map Window.lower).sum < ((w :: ws).map Window.upper).sum := by
  induction ws generalizing w with
  | nil => simpa using ok w (by simp)
  | cons u us ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact add_lt_add (ok _ (by simp)) (ih u fun i hi => ok i (List.mem_cons_of_mem _ hi))

/-- The attainable endpoint differences are exactly the sum interval,
provided all local intervals are nonempty. -/
theorem path_iff (w : Window) (ws : List Window) (p q : ℝ) :
    path (w :: ws) p q ↔
      (∀ i ∈ w :: ws, i.lower < i.upper) ∧
      ((w :: ws).map Window.lower).sum < p-q ∧
      p-q < ((w :: ws).map Window.upper).sum := by
  induction ws generalizing w p with
  | nil =>
    simp [path]
    exact fun h k => h.trans k
  | cons u us ih =>
    have cons_sum (f : Window → ℝ) :
        ((w :: u :: us).map f).sum = f w + ((u :: us).map f).sum := by simp
    rw [path, List.forall_mem_cons, cons_sum Window.lower, cons_sum Window.upper]
    constructor
    · rintro ⟨s, ⟨hl, hr⟩, fit⟩
      obtain ⟨ok, ha, hb⟩ := (ih u s).mp fit
      exact ⟨⟨hl.trans hr, ok⟩, by linarith, by linarith⟩
    · rintro ⟨⟨hl, ok⟩, hz, hu⟩
      obtain ⟨t, ht, ha, hb⟩ := split_difference hl (totals u us ok) hz hu
      refine ⟨p-t, by simpa using ht, (ih u (p-t)).mpr ⟨ok, ?_, ?_⟩⟩ <;> linarith

/-- A simple cycle must close with the initial shift. For a graph with
extra chords the condition is necessary on every cycle tested. -/
theorem cycle_iff (w : Window) (ws : List Window) (p : ℝ) :
    path (w :: ws) p p ↔
      (∀ i ∈ w :: ws, i.lower < i.upper) ∧
      ((w :: ws).map Window.lower).sum < 0 ∧
      0 < ((w :: ws).map Window.upper).sum := by
  simpa using path_iff w ws p p

/-- Pairwise feasible shifts can still contradict one another. -/
example (p : ℝ) : ¬ path [⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩] p p := by
  intro fit
  have neg := ((cycle_iff _ _ _).mp fit).2.1
  norm_num at neg

/-- Equality at an endpoint is a tie. -/
example : ¬ path [⟨0, 1⟩, ⟨0, 2⟩] 0 0 := by
  intro fit
  have neg := ((cycle_iff _ _ _).mp fit).2.1
  norm_num at neg

end
end NERVA.Dynamics.RoleCycle
