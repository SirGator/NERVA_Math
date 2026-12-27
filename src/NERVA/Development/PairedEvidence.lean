module

public import NERVA.Development.ActivityFormation
public import Mathlib.Tactic.Linarith

/-!
# Evidence under reversal of two stimulus assignments

Each observation contains one source magnitude followed by two possible
receiver magnitudes. The source must be measured before the two branches
diverge. Both responses may include arbitrary stimulus-dependent background.
No independence or linear response assumption is needed.
-/

@[expose] public section

namespace NERVA.Development.PairedEvidence

open NERVA.Development.ActivityFormation

noncomputable section

abbrev Observation := ℝ × ℝ × ℝ

def paired (xs : List Observation) : List Pair := xs.map fun p => (p.1, p.2.1)

def reversed (xs : List Observation) : List Pair := xs.map fun p => (p.1, p.2.2)

/-- The effect is a signed difference of magnitudes. It is not rectified. -/
def effect (xs : List Observation) : List Pair := xs.map fun p => (p.1, p.2.1 - p.2.2)

/-- Balanced control presenting each source with both responses. -/
def balanced (xs : List Observation) : List Pair := paired xs ++ reversed xs

private theorem sum_diff {α : Type} (xs : List α) (f g : α → ℝ) :
    (xs.map (fun x => f x - g x)).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Linear contrast at the observed source. A common response term
cancels even when it is correlated with the first stimulus. -/
theorem contrast (xs : List Observation) :
    (collect (paired xs)).co - (collect (reversed xs)).co =
      (collect (effect xs)).co := by
  by_cases h : xs = []
  · subst xs
    simp [paired, reversed, effect, collect, empty]
  have hn : (0 : ℝ) < xs.length := by exact_mod_cast List.length_pos_iff.mpr h
  have a := centered (paired xs)
  have b := centered (reversed xs)
  have e := centered (effect xs)
  simp only [paired, reversed, effect, List.length_map, List.map_map,
    Function.comp_def, mul_sub, sum_diff] at a b e ⊢
  apply mul_left_cancel₀ hn.ne'
  rw [mul_sub, a, b, e]
  ring

/-- Dividing by twice the observation count gives the average of
the two population covariances. The number of samples has doubled. -/
theorem balanced_total (xs : List Observation) :
    (collect (balanced xs)).co =
      (collect (paired xs)).co + (collect (reversed xs)).co := by
  by_cases h : xs = []
  · subst xs
    simp [balanced, paired, reversed, collect, empty]
  have hn : (0 : ℝ) < xs.length := by exact_mod_cast List.length_pos_iff.mpr h
  have a := centered (paired xs)
  have b := centered (reversed xs)
  have c := centered (balanced xs)
  simp only [balanced, paired, reversed, List.length_map, List.length_append, Nat.cast_add,
    List.map_append, List.sum_append, List.map_map, Function.comp_def] at a b c ⊢
  apply mul_left_cancel₀ (add_pos hn hn).ne'
  rw [c]
  linarith only [a, b]

/-- The two passes of an unchanged assignment double its co-moment.
Thus the paired, reversed and balanced controls can be compared at the
same count using one list of unique observations. -/
theorem repeat_total (xs : List Pair) :
    (collect (xs ++ xs)).co = 2 * (collect xs).co := by
  by_cases h : xs = []
  · subst xs
    simp [collect, empty]
  have hn : (0 : ℝ) < xs.length := by exact_mod_cast List.length_pos_iff.mpr h
  apply mul_left_cancel₀ (add_pos hn hn).ne'
  rw [pooled]
  ring

/-- Per-source testable identity at equal counts. A control sees each
response once while the two fixed assignments repeat their own pass. -/
theorem control_identity (xs : List Observation) :
    (collect (paired xs ++ paired xs)).co - (collect (balanced xs)).co =
      (collect (effect xs)).co ∧
    (collect (balanced xs)).co - (collect (reversed xs ++ reversed xs)).co =
      (collect (effect xs)).co := by
  rw [repeat_total, repeat_total, balanced_total, ← contrast]
  constructor <;> ring

/-- At fixed spatial eligibility and sufficient samples, one assignment
passes and its reversal fails exactly in this interval. Candidate ranking
and the available contact budget can still prevent installation. -/
theorem selective_iff (xs : List Observation) (τ : ℝ) :
    (τ * (paired xs).length ≤ (collect (paired xs)).co ∧
      (collect (reversed xs)).co < τ * (reversed xs).length) ↔
    -(collect (effect xs)).co ≤ (collect (balanced xs)).co - τ * (balanced xs).length ∧
      (collect (balanced xs)).co - τ * (balanced xs).length < (collect (effect xs)).co := by
  rw [balanced_total, ← contrast]
  simp only [balanced, paired, reversed, List.length_map, List.length_append, Nat.cast_add]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- If the response difference does not depend on the stimulus, there is
no preference in the co-moment. This also covers a silent output. -/
theorem constant_effect (xs : List Observation) (c : ℝ)
    (h : ∀ p ∈ xs, p.2.1 - p.2.2 = c) :
    (collect (paired xs)).co = (collect (reversed xs)).co := by
  rw [← sub_eq_zero, contrast]
  have sums : (xs.map (fun p => p.2.1 - p.2.2)).sum = xs.length * c ∧
      (xs.map (fun p => p.1 * (p.2.1 - p.2.2))).sum = (xs.map Prod.fst).sum * c := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx := h x (by simp)
      obtain ⟨a,b⟩ := ih (fun p hp => h p (by simp [hp]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one, hx, a, b]
      constructor <;> ring
  by_cases he : xs = []
  · subst xs
    rfl
  have hn : (0 : ℝ) < xs.length := by exact_mod_cast List.length_pos_iff.mpr he
  have e := centered (effect xs)
  simp only [effect, List.length_map, List.map_map, Function.comp_def, sums.1, sums.2] at e ⊢
  apply mul_left_cancel₀ hn.ne'
  rw [e]
  ring

end
end NERVA.Development.PairedEvidence
