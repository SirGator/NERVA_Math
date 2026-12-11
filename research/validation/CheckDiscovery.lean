import Research.Model.FrozenPrograms
import Mathlib.Tactic.Ring

/-! Independent audit of the frozen run. No theorem or proof state is
passed to the learner. All claims concern the exported expressions. -/
namespace Research.FrozenPrograms

theorem quantity_spec (x y : Nat) : quantity x y = x * y := by
  induction x with
  | zero => simp [quantity]
  | succ x ih =>
    change quantity x y + y = (x + 1) * y
    rw [ih, Nat.succ_mul]

example : quantity 3 4 = 4 + 4 + 4 := by decide

theorem inference (A B C : Prop) (h : premises A B C) : A → C :=
  fun a => h.2 (h.1 a)

-- Neither premise on its own suffices.
example : ¬ (∀ A B C : Prop, (A → B) → (A → C)) :=
  fun h => h True True False id trivial

example : ¬ (∀ A B C : Prop, (B → C) → (A → C)) :=
  fun h => h True False False id trivial

private theorem update_eq_max :
    (fun s i : Int => if s < i then i else s) = max := by
  funext s i
  rw [Int.max_def]
  split <;> split <;> omega

theorem algorithm_spec (xs : List Int) : algorithm xs = xs.max? := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change some ((x :: xs).foldl (fun s i => if s < i then i else s) x) =
      some (xs.foldl max x)
    rw [update_eq_max, List.foldl_cons, max_self]

theorem is_largest (xs : List Int) (m : Int) :
    algorithm xs = some m ↔ m ∈ xs ∧ ∀ x ∈ xs, x ≤ m := by
  rw [algorithm_spec, List.max?_eq_some_iff]

theorem combined_spec (groups : List (Nat × Nat)) :
    pipeline groups = (groups.map fun xy => Int.ofNat (xy.1 * xy.2)).max? := by
  simp only [pipeline, algorithm_spec, quantity_spec]

theorem conjectures_hold : allClaims := by
  unfold allClaims claim0 claim1 claim2
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intros
    simp only [quantity_spec]
    ring

-- Transfer to the seven desktop positions. This is conditional on the
-- observed key effects and the specified distance objective. The proof
-- covers either orientation, independently of camera recognition.
def score (p g : Nat) : Int := -(((p - g) + (g - p) : Nat) : Int)

theorem nearer_step (x g : Nat) (hx : x < 7) (hg : g < 7) (away : x ≠ g) :
    let l := score (x - 1) g
    let r := score (min (x + 1) 6) g
    let next := if x < g then r else l
    l ≠ r ∧ algorithm [l, r] = some next ∧ algorithm [r, l] = some next ∧
      next = score x g + 1 := by
  dsimp only
  rw [is_largest, is_largest]
  simp only [List.mem_cons, List.not_mem_nil, or_false, score]
  split <;> refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intros <;> omega

end Research.FrozenPrograms
