module

public import Research.Scaling.RegionalMass

@[expose] public section

/-! LR-0087. A soft spatial census, independent of biological function.
A target receives fractions of the contact count and the weighted
excitation and inhibition. Regions never route messages. -/
namespace Research.Conditioning.Regions
open Scaling.RegionalMass Finset

noncomputable section

variable {R V E : Type*} [Fintype R] [Fintype V] [Fintype E]
variable (p : Partition R V)

def cells (i : R) := mass p i (fun _ => 1)
def incoming (dst : E → V) (i : R) := ∑ e, p.w i (dst e)
def density (occupancy volume : ℝ) := occupancy / volume

theorem cells_nonnegative (i : R) : 0 ≤ cells p i := by
  unfold cells mass
  exact sum_nonneg fun v _ => mul_nonneg (p.unit i v).1 zero_le_one

theorem recruitment (i : R) (active : V → ℝ)
    (legal : ∀ v, active v ∈ Set.Icc (0:ℝ) 1) :
    mass p i active ∈ Set.Icc (0:ℝ) (cells p i) := by
  unfold cells mass
  exact ⟨sum_nonneg fun v _ => mul_nonneg (p.unit i v).1 (legal v).1,
    sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (legal v).2 (p.unit i v).1⟩

theorem rate_box (i : R) (active : V → ℝ) (present : 0 < cells p i)
    (legal : ∀ v, active v ∈ Set.Icc (0:ℝ) 1) :
    mass p i active / cells p i ∈ Set.Icc (0:ℝ) 1 := by
  have b := recruitment p i active legal
  exact ⟨div_nonneg b.1 present.le,(div_le_one present).mpr b.2⟩

omit [Fintype V] in
theorem arrivals (src dst : E → V) (i : R) :
    ∑ j, flow p src dst (fun _ => 1) j i = incoming p dst i := by
  unfold flow incoming
  rw [sum_comm]
  simp [← sum_mul,p.norm]

omit [Fintype V] in
theorem incoming_total (dst : E → V) :
    ∑ i, incoming p dst i = Fintype.card E := by
  unfold incoming
  rw [sum_comm]
  simp [p.norm]

/-- A common *post hoc* density comparison is meaningful only if
volume and membership are measured consistently. -/
theorem density_growth {a b v w : ℝ} (pos : 0 < v) (next : 0 < w) :
    density a v ≤ density b w ↔ a*w ≤ b*v := div_le_div_iff₀ pos next

theorem rescale {k v : ℝ} (growth : 0 < k) (space : 0 < v) (a : ℝ) :
    density (k*a) (k*v) = density a v := by
  unfold density
  field_simp

theorem weighted_degree (dst : E → V) (all : ∀ i, 0 < cells p i) :
    ∑ i, cells p i * (incoming p dst i / cells p i) = Fintype.card E := by
  rw [← incoming_total p dst]
  apply sum_congr rfl
  intro i _
  have := all i
  field_simp

/-- Under a prescribed ceiling in every region, fractional overlaps
cannot create extra total contact capacity. -/
theorem regional_ceiling (dst : E → V) (limit : ℝ)
    (cap : ∀ i, incoming p dst i ≤ limit*cells p i) :
    (Fintype.card E:ℝ) ≤ limit*Fintype.card V := by
  have h := sum_le_sum (s := univ) (fun i _ => cap i)
  rw [incoming_total, ← mul_sum] at h
  simpa [cells,vertex_total] using h

/-- Equal regional mass cannot identify cell-level specialization. -/
theorem indistinct :
    ∃ (partition : Partition Bool Bool) (x y : Bool → ℝ),
      x ≠ y ∧ (∀ i, mass partition i x = mass partition i y) := by
  let partition : Partition Bool Bool :=
    ⟨fun _ _ => 1/2, by intros; norm_num, by intro v; norm_num [Fintype.sum_bool]⟩
  refine ⟨partition,fun i => if i then 1 else 0,fun i => if i then 0 else 1,?_,?_⟩
  · intro eq
    simpa using congrFun eq true
  · intro i
    norm_num [mass,partition,Fintype.sum_bool]

end
end Research.Conditioning.Regions
