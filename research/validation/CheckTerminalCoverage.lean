import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic

/-! H116. Direct one-plane contacts from the visual raster to the receiver
cells of one action-copy port. A missing direct contact does not exclude other
routes through recurrent connections. The tiling results require one
receiver per tile with the same displacement across that port and plane. -/
namespace Research.TerminalCoverage

abbrev Pixel := Fin 64 × Fin 64
abbrev Tile := Fin 16 × Fin 16
abbrev Offset := Fin 4 × Fin 4
abbrev Port := Fin 29

variable {Cell : Type} [Fintype Cell]

/-- Arbitrary wiring, even allowing repeated contacts. -/
def missing (input : Cell × Offset → Pixel) :=
  (Finset.univ.image input)ᶜ

theorem missing_bound (input : Cell × Offset → Pixel) :
    4096 - Fintype.card Cell * 16 ≤ (missing input).card := by
  rw [missing, Finset.card_compl]
  have h : (Finset.univ.image input).card ≤ Fintype.card Cell * 16 := by
    simpa [Offset] using (Finset.card_image_le (s := Finset.univ) (f := input))
  simpa [Pixel] using Nat.sub_le_sub_left h (Fintype.card Pixel)

theorem half_width (input : Fin 128 × Offset → Pixel) : 2048 ≤ (missing input).card := by
  simpa using missing_bound input

theorem minimum (input : Cell × Offset → Pixel) (full : Function.Surjective input) :
    256 ≤ Fintype.card Cell := by
  have h := Fintype.card_le_of_surjective input full
  simp [Pixel, Offset] at h
  omega

/-- Coordinate decomposition into tile and offset followed by a common
cyclic translation. Each port and plane may have its own translation. -/
def layout (v : Pixel) : Tile × Offset ≃ Pixel :=
  ((Equiv.prodProdProdComm (Fin 16) (Fin 16) (Fin 4) (Fin 4)).trans
    (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)).trans (Equiv.addRight v)

theorem coordinates (v : Pixel) (t : Tile) (d : Offset) :
    ((layout v (t,d)).1.val, (layout v (t,d)).2.val) =
    ((d.1.val + 4*t.1.val + v.1.val) % 64, (d.2.val + 4*t.2.val + v.2.val) % 64) := by
  rfl

theorem exactly_once (v p : Pixel) : ∃! a, layout v a = p := by
  refine ⟨(layout v).symm p, (layout v).apply_symm_apply p, ?_⟩
  intro a h
  exact (layout v).injective (h.trans ((layout v).apply_symm_apply p).symm)

/-- Restricting to a specified active subset gives a geometric count.
Which cells spike is a separate dynamical question. -/
theorem active_subset (v : Pixel) (active : Finset Tile) :
    ((active ×ˢ (Finset.univ : Finset Offset)).image (layout v)).card = active.card * 16 := by
  rw [Finset.card_image_of_injective _ (layout v).injective, Finset.card_product]
  simp [Offset]

/-- At least 7424 distinct core cells are needed for 29 disjoint ports
if every port covers one whole plane. The cells may also read other planes. -/
theorem disjoint_minimum {Core : Type} [Fintype Core]
    (source : Port × Cell → Core) (separate : Function.Injective source)
    (wiring : Port → Cell × Offset → Pixel) (full : ∀ k, Function.Surjective (wiring k)) :
    7424 ≤ Fintype.card Core := by
  apply le_trans _ (Fintype.card_le_of_injective source separate)
  have size := minimum (wiring 0) (full 0)
  rw [Fintype.card_prod, show Fintype.card Port = 29 by simp [Port]]
  omega

/-- Equal contact weights. Each receiver reads the sum of its 16 inputs. -/
def load (v : Pixel) (f : Pixel → ℕ) (t : Tile) := ∑ d, f (layout v (t,d))

theorem per_port (v : Pixel) (f : Pixel → ℕ) : (∑ t, load v f t) = ∑ p, f p := by
  simpa only [Fintype.sum_prod_type, load] using (layout v).sum_comp f

theorem all_ports (v : Port → Pixel) (f : Pixel → ℕ) :
    (∑ k, ∑ t, load (v k) f t) = 29 * ∑ p, f p := by
  simp [per_port, Port]

/-- With disjoint groups the contact sum also holds when counting each
physical receiver only once. This counts raw arrivals before per-cell gains. -/
theorem disjoint_total {Core : Type} [DecidableEq Core]
    (source : Port × Tile → Core) (separate : Function.Injective source)
    (v : Port → Pixel) (f : Pixel → ℕ) (received : Core → ℕ)
    (assignment : ∀ k t, received (source (k,t)) = load (v k) f t) :
    (Finset.univ.image source).card = 7424 ∧
    (∑ c ∈ Finset.univ.image source, received c) = 29 * ∑ p, f p := by
  constructor
  · rw [Finset.card_image_of_injective _ separate]
    simp [Port, Tile]
  · rw [Finset.sum_image separate.injOn, Fintype.sum_prod_type]
    simp only [assignment, all_ports]

/-- Every input has a direct recipient. Even so, a single spike activates
no cell under a threshold of two with unit contacts and no other drive.
This is a counterexample to an inference from geometry alone. -/
theorem subthreshold (v p : Pixel) :
    let f : Pixel → ℕ := fun q => if q = p then 1 else 0
    (∑ t, load v f t) = 1 ∧ ∀ t, load v f t < 2 := by
  intro f
  have one : (∑ t, load v f t) = 1 := by simp [per_port, f]
  refine ⟨one, fun t => ?_⟩
  have le : load v f t ≤ ∑ j, load v f j :=
    Finset.single_le_sum (f := load v f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  omega

end Research.TerminalCoverage
