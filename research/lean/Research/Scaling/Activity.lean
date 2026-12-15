module

public import Mathlib

@[expose] public section

/-! LR-0074 · NSCRD. Activity fractions are optional on the empty population. -/
namespace Research.Scaling.Activity

def fraction {n : ℕ} (a : Finset (Fin n)) : Option ℚ :=
  if n = 0 then none else some ((a.card:ℚ)/n)

def codes {X Y : Type*} [Fintype X] [DecidableEq Y] (f : X → Y) :=
  Finset.univ.image f

def equivalent {X Y : Type*} (f : X → Y) : Setoid X := Setoid.ker f

theorem full_recruitment {n : ℕ} {X : Type*} [Fintype X] [Nonempty X]
    (f : X → Finset (Fin n)) (all : ∀ x, (f x).card = n) :
    (codes f).card = 1 := by
  have eq : f = fun _ => Finset.univ := by
    funext x
    exact Finset.eq_univ_of_card (f x) (by simp [all])
  rw [eq, codes, Finset.image_const (Finset.univ_nonempty), Finset.card_singleton]

theorem sparse_separation (n : ℕ) :
    Function.Injective (fun i : Fin n => ({i} : Finset (Fin n))) := by
  intro i j h
  simpa using h

noncomputable def adapt (lo hi rate target seen θ : ℝ) :=
  max lo (min hi (θ + rate*(seen-target)))

theorem threshold_interval (lo hi rate target seen θ : ℝ) (valid : lo ≤ hi) :
    adapt lo hi rate target seen θ ∈ Set.Icc lo hi :=
  ⟨le_max_left _ _, max_le valid (min_le_left _ _)⟩

theorem threshold_fixed {lo hi θ : ℝ} (rate target : ℝ) (box : θ ∈ Set.Icc lo hi) :
    adapt lo hi rate target target θ = θ := by
  simp [adapt,min_eq_right box.2,max_eq_right box.1]

end Research.Scaling.Activity
