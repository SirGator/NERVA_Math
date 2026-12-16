module

public import Research.Perception.RelaySymmetry

@[expose] public section

/-! LR-0090-A. Enumerate the paired inhibitory contacts on the 8×8 lattice.
The six channels are RGB times sign. The last bit selects bank R or O.
A control replaces targets, it does not add a neighbourhood. -/
namespace Research.Perception.LateralPools

inductive Layout where
  | own | near | far
  deriving DecidableEq

instance : Fintype Layout where
  elems := {.own,.near,.far}
  complete m := by cases m <;> decide

def mask : Layout → ℕ
  | .own => 0
  | .near => 2
  | .far => 4

def column (mode : Layout) (x : Fin 8) : Fin 8 :=
  ⟨x.val ^^^ mask mode, (by decide : ∀ l i, (Fin.val (n:=8) i ^^^ mask l) < 8) mode x⟩

theorem column_laws : ∀ m x, column m (column m x) = x ∧
    Nat.dist (column m x).val x.val = mask m ∧
    (column m x).val % 2 = x.val % 2 ∧
    ((column m x).val / 2 = x.val / 2 ↔ m = .own) := by decide

abbrev Pool := Fin 4 × Fin 4 × Fin 6
abbrev Slot := Fin 8 × Fin 8 × Fin 6
abbrev Branch := Fin 2 × Fin 2 × Bool
abbrev Edge := Pool × Branch
abbrev Receiver := Slot × Bool

def join (x : Fin 4) (i : Fin 2) : Fin 8 := ⟨2*x.val+i.val,by omega⟩
def block (x : Fin 8) : Fin 4 := ⟨x.val/2, by omega⟩
def offset (x : Fin 8) : Fin 2 := ⟨x.val%2, by omega⟩

theorem address :
    (∀ x i, block (join x i) = x ∧ offset (join x i) = i) ∧
    (∀ x, join (block x) (offset x) = x) := by decide

def target (m : Layout) (e : Edge) : Receiver :=
  ((column m (join e.1.1 e.2.1),join e.1.2.1 e.2.2.1,e.1.2.2),e.2.2.2)

def incoming (m : Layout) (v : Receiver) : Edge :=
  ((block (column m v.1.1),block v.1.2.1,v.1.2.2),
    offset (column m v.1.1),offset v.1.2.1,v.2)

theorem decode (m : Layout) (e : Edge) : incoming m (target m e) = e := by
  rcases e with ⟨⟨x,y,c⟩,i,j,b⟩
  simp [incoming,target,(column_laws m _).1,(address.1 _ _).1,(address.1 _ _).2]

theorem encode (m : Layout) (v : Receiver) : target m (incoming m v) = v := by
  rcases v with ⟨⟨x,y,c⟩,b⟩
  simp [incoming,target,address.2,(column_laws m _).1]

def assignment (m : Layout) : Edge ≃ Receiver :=
  ⟨target m,incoming m,decode m,encode m⟩

theorem unique_source (m : Layout) (v : Receiver) : ∃! e, target m e = v :=
  ⟨incoming m v,encode m v,fun e h => by rw [← h,decode]⟩

theorem fixed_fan (m : Layout) (u : Pool) :
    (Finset.univ.image fun b => target m (u,b)).card = 8 := by
  have inj : Function.Injective (fun b => target m (u,b)) := by
    intro b c h
    exact congrArg Prod.snd ((assignment m).injective h)
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ]
  decide

theorem same_tile_iff (m : Layout) (e : Edge) :
    block (target m e).1.1 = e.1.1 ↔ m = .own := by
  have h (x : Fin 8) : block (column m x) = block x ↔ m = .own := by
    rw [Fin.ext_iff]
    exact (column_laws m x).2.2.2
  have paired := h (join e.1.1 e.2.1)
  rw [(address.1 e.1.1 e.2.1).1] at paired
  exact paired

theorem fixed_resources :
    Fintype.card Pool = 96 ∧ Fintype.card Edge = 768 ∧
    Fintype.card (RelaySymmetry.Vertex Slot Pool) = 1248 ∧
    Fintype.card (RelaySymmetry.Contact Slot) = 3456 := by
  have h := RelaySymmetry.resources Slot Pool
  rw [h.1,h.2]
  simp [Slot,Pool,Edge,Branch]

/-- Fixed releases are permuted. A change of spiking in the recurrent
network can change the releases themselves and is not included here. -/
theorem permutation_total {M : Type*} [AddCommMonoid M] (m : Layout) (value : Edge → M) :
    ∑ v, value (incoming m v) = ∑ e, value e :=
  Equiv.sum_comp (assignment m).symm value

noncomputable section

/-- Compensation with positive multiplicative attenuation a. -/
def nominal (desired a : ℝ) : ℝ := desired / a

theorem compensated {a : ℝ} (pos : 0 < a) (desired : ℝ) :
    nominal desired a * a = desired := div_mul_cancel₀ _ pos.ne'

theorem under_cap {a : ℝ} (pos : 0 < a) (desired cap : ℝ) :
    nominal desired a ≤ cap ↔ desired ≤ cap*a := div_le_iff₀ pos

theorem exponential_compensation {length scale : ℝ} (desired : ℝ) :
    desired * Real.exp (length / scale) * Real.exp (-(length / scale)) = desired := by
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end
end Research.Perception.LateralPools
