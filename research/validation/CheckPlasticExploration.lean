import Research.Model.PlasticMemory

/-! Conditional comparisons between two locations in one context.
n counts completed rounds. The proof does not assume that test labels
or knowledge about a hidden panel are available to the controller. -/
namespace Research.PlasticExploration

def novelty (n : ℕ) : ℚ := 8 / (1 + (n : ℚ))

def drive (s : ℚ) (n : ℕ) : ℚ := s + novelty n

theorem fewer_visits {n m : ℕ} (h : n < m) : novelty m < novelty n := by
  have lt : (n : ℚ) < m := by exact_mod_cast h
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  unfold novelty
  exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)

theorem select_unvisited (s : ℚ) (small : s < 4) :
    drive s 1 < drive 0 0 := by
  norm_num [drive, novelty]
  linarith

theorem too_strong (s : ℚ) (large : 4 < s) :
    drive 0 0 < drive s 1 := by
  norm_num [drive, novelty]
  linarith

theorem revisit_iff (s t : ℚ) (n m : ℕ) :
    drive t m < drive s n ↔ novelty m - novelty n < s - t := by
  unfold drive
  constructor <;> intro h <;> linarith

variable {State : Type}

def run (start : State) (learn : State → Fin 3 → State)
    (choose : State → Fin 3) : ℕ → State
  | 0 => start
  | n+1 =>
    let s := run start learn choose n
    learn s (choose s)

/-- Once a first field has positive drive, a maximizing controller can
remain trapped indefinitely. Only updates at that field must preserve
the hypothesis. The other actions may have arbitrary effects. -/
theorem greedy_capture (start : State) (learn : State → Fin 3 → State)
    (choose : State → Fin 3) (score : State → Fin 3 → ℚ)
    (region : State → Prop) (initial : region start)
    (stable : ∀ s, region s → region (learn s 0))
    (greedy : ∀ s, score s 0 ≤ score s (choose s))
    (positive : ∀ s, region s → 0 < score s 0)
    (unseen : ∀ s, region s → ∀ i, i ≠ 0 → score s i = 0)
    (n : ℕ) : choose (run start learn choose n) = 0 := by
  have locked : ∀ s, region s → choose s = 0 := by
    intro s hs
    by_contra h
    have bound := greedy s
    rw [unseen s hs (choose s) h] at bound
    exact (not_lt.mpr bound) (positive s hs)
  apply locked
  induction n with
  | zero => exact initial
  | succ n ih =>
    simp only [run, locked _ ih]
    exact stable _ ih

#print axioms fewer_visits
#print axioms select_unvisited
#print axioms too_strong
#print axioms revisit_iff
#print axioms greedy_capture

end Research.PlasticExploration
