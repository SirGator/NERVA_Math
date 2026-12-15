module

public import Research.LinkStudy.Timing
public import Research.LinkStudy.Overlap

@[expose] public section

/-! LR-0083. A readout includes each cell at most once per window.
No retraining or resimulation is part of the window comparison. -/
namespace Research.LinkStudy.Readout
open Finset Overlap Timing

abbrev Events := Finset (ℤ × ℕ)

def selected (e : Events) (c r : ℤ) := e.filter (fun z => inside c r z.1)
def seen (e : Events) (c r : ℤ) := (selected e c r).image Prod.snd
def wins (s a b : Cells) (q : ℕ) := q ≤ score s a ∧ score s b < score s a
instance (s a b : Cells) (q : ℕ) : Decidable (wins s a b q) := by
  unfold wins
  infer_instance

theorem widening (e : Events) (c : ℤ) {r s : ℤ} (larger : r ≤ s) :
    seen e c r ⊆ seen e c s := by
  apply image_mono
  intro z hz
  obtain ⟨mem,hit⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem, le_trans hit larger⟩

theorem no_double_event (e : Events) {x y r s : ℤ} (order : x ≤ y) (left : 0 ≤ r)
    (right : 0 ≤ s) (gap : r+s < y-x) : Disjoint (selected e x r) (selected e y s) :=
  disjoint_left.mpr fun z hx hy => (separated_iff order left right).mpr gap
    ⟨z.1,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩

theorem event_vs_cell :
    ∃ e : Events, Disjoint (selected e 0 0) (selected e 1 0) ∧
      ¬ Disjoint (seen e 0 0) (seen e 1 0) :=
  ⟨{(0,7),(1,7)},by decide⟩

theorem nondecreasing_score {s t : Cells} (larger : s ⊆ t) (target : Cells) :
    score s target ≤ score t target :=
  card_le_card (inter_subset_inter larger (Subset.refl _))

theorem additional {s t : Cells} (larger : s ⊆ t) (target : Cells) :
    score t target = score s target + score (t \ s) target := by
  have split : (t ∩ target) \ (s ∩ target) = (t \ s) ∩ target := by
    ext x; simp only [mem_sdiff,mem_inter]; tauto
  have total := card_sdiff_add_card_eq_card
    (inter_subset_inter larger (Subset.refl target))
  rw [split,add_comm] at total
  exact total.symm

/-- At fixed events a positive old margin is exactly the number of
additional unopposed rival cells needed to destroy strict dominance. -/
theorem survival {s t a b : Cells} {q : ℕ} (larger : s ⊆ t) (old : wins s a b q) :
    wins t a b q ↔ score (t \ s) b < score s a - score s b + score (t \ s) a := by
  unfold wins at *
  rw [additional larger a, additional larger b]
  omega

theorem lost_in_wide :
    ∃ e : Events, wins (seen e 1500 0) {1,2} {3,4} 2 ∧
      ¬wins (seen e 1500 100) {1,2} {3,4} 2 :=
  ⟨{(1500,1),(1500,2),(1450,3),(1600,4)},by decide⟩

theorem regained_in_wide :
    ∃ e : Events, ¬wins (seen e 1500 0) {1,2} {3,4} 2 ∧
      wins (seen e 1500 100) {1,2} {3,4} 2 :=
  ⟨{(1500,1),(1450,2),(1600,4)},by decide⟩

end Research.LinkStudy.Readout
