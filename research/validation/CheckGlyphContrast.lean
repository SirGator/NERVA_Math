import Research.Model.PairedMotor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic

/-!
Matched glyph interventions. Full frames include every pixel and channel.
The mask belongs to the audit, never the controller. A blind fork starts
with the same complete neural, RNG and timing state and pending action.
All other task-dependent channels must be absent. Stateful encoders and
their random draws belong in S. V is the input after the deterministic
front end. No result here establishes semantic recognition.
-/
namespace Research.GlyphContrast
open PairedMotor

abbrev Frame (P C : Type) := P → C

def outside {P C : Type} (region : P → Bool) (x y : Frame P C) :=
  ∀ p, region p = false → x p = y p

/-- Replace only the named coordinates, identically in both arms. -/
def patch {P C : Type} (region : P → Bool) (replacement x : Frame P C) : Frame P C :=
  fun p => if region p then replacement p else x p

section Fork
variable {P C S K V : Type} (region : P → Bool) (sensor : Frame P C → V)
    (step : S → K → V → S × K) (initial : S × K)
    (left right : World (Frame P C) K)

/-- K is the actual physical output, including idle. Its copy becomes
the next motor input. S includes any private decoder or gate state. -/
def tick (s : S × K) (v : V) : (S × K) × K :=
  let next := step s.1 s.2 v
  (next, next.2)

def frameAt (i : Nat) := left (run (tick step) (sensor ∘ left) initial i).2

def output (i : Nat) := emitted (tick step) (sensor ∘ left) initial i

/-- Index t is zero-based. The frame used for the differing decision
is included, any consequence of that decision is excluded. It suffices
to audit the actual two paths until their first different output.
The result holds for any differing output satisfying the same audit. -/
theorem contrast (t : Nat)
    (matched : ∀ i ≤ t, outside region (frameAt sensor step initial left i)
      (frameAt sensor step initial right i))
    (changed : output sensor step initial left t ≠ output sensor step initial right t) :
    ∃ i ≤ t,
      (∀ j < i, sensor (frameAt sensor step initial left j) =
        sensor (frameAt sensor step initial right j)) ∧
      run (tick step) (sensor ∘ left) initial i = run (tick step) (sensor ∘ right) initial i ∧
      sensor (frameAt sensor step initial left i) ≠ sensor (frameAt sensor step initial right i) ∧
      ∃ p, region p = true ∧ frameAt sensor step initial left i p ≠
        frameAt sensor step initial right i p := by
  rcases coupling (tick step) (sensor ∘ left) (sensor ∘ right) initial (t+1) with
    ⟨same, _⟩ | ⟨i, hi, before, state, different⟩
  · have eq := indistinguishable (tick step) (sensor ∘ left) (sensor ∘ right) initial t
      (fun j hj => same j (by omega))
    apply False.elim
    apply changed
    unfold output emitted
    rw [eq, same t (Nat.lt_succ_self _)]
  · have le := Nat.le_of_lt_succ hi
    refine ⟨i, le, before, state, different, ?_⟩
    by_contra absent
    have frames : frameAt sensor step initial left i = frameAt sensor step initial right i := by
      funext p
      cases h : region p with
      | false => exact matched i le p h
      | true =>
        by_contra diff
        exact absent ⟨p, h, diff⟩
    exact different (congrArg sensor frames)

/-- A replacement may be a fixed glyph, an arbitrary image or a blank
patch. Check the background on the *replacement* paths: masking can itself
change actions and all subsequent screens. For every prefix up to n,
the complete checkpoint and entire physical history are identical. -/
theorem replacement (fill : Frame P C) (n : Nat)
    (matched : ∀ i < n,
      outside region (frameAt sensor step initial (patch region fill ∘ left) i)
        (frameAt sensor step initial (patch region fill ∘ right) i)) :
    ∀ k ≤ n, run (tick step) (sensor ∘ patch region fill ∘ left) initial k =
      run (tick step) (sensor ∘ patch region fill ∘ right) initial k := by
  intro k hk
  apply indistinguishable
  intro i hi
  apply congrArg sensor
  funext p
  cases h : region p with
  | false => exact matched i (by omega) p h
  | true => simp [Function.comp, patch, h]

end Fork

section Pooling
variable {P : Type}

/-- Exact rational means, per channel. Integer and floating rounding are
outside the statement. A shared tile of m pixels with r potentially changed
pixels attenuates a uniform per-pixel bound ε to at most r ε / m. -/
theorem mean_bound (tile : Finset P) (region : P → Bool) (x y : Frame P ℚ)
    (matched : outside region x y) (ε : ℚ)
    (bounded : ∀ p ∈ tile, region p = true → |x p - y p| ≤ ε) :
    |(∑ p ∈ tile, x p) / (tile.card : ℚ) - (∑ p ∈ tile, y p) / (tile.card : ℚ)| ≤
      ((tile.filter fun p => region p).card : ℚ) * ε / tile.card := by
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg tile.card : (0 : ℚ) ≤ tile.card), ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have reduce : ∑ p ∈ tile, (x p - y p) =
      ∑ p ∈ tile.filter (fun p => region p), (x p - y p) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp absent
    have off : region p = false := by
      cases h : region p
      · rfl
      · exact (absent (Finset.mem_filter.mpr ⟨hp, h⟩)).elim
    exact sub_eq_zero.mpr (matched p off)
  rw [reduce]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have h := Finset.sum_le_sum (s := tile.filter (fun p => region p))
    (fun p hp => bounded p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
  simpa only [Finset.sum_const, nsmul_eq_mul] using h
end Pooling

namespace Control
-- Only coordinate true changes. The controller responds to it with
-- the opposite key. A visible causal contrast can yield zero correct keys.
def image (target : Bool) (_ : List Bool) (p : Bool) := target && p
def invert (_ : Unit) (_ : Bool) (frame : Frame Bool Bool) := ((), !frame true)

example :
    outside id (image false []) (image true []) ∧
    output id invert ((), false) (image false) 0 ≠ output id invert ((), false) (image true) 0 ∧
    ∀ target, output id invert ((), false) (image target) 0 ≠ target := by
  refine ⟨?_, by decide, ?_⟩
  · intro p off
    change p = false at off
    rw [off]
    rfl
  · intro target
    cases target <;> decide
end Control

end Research.GlyphContrast
