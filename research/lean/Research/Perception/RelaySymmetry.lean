module

public import Mathlib

@[expose] public section

/-! LR-0089. A symmetric circuit as a comparison model. Bank false denotes
the observed bank O, true its mirror R. All synapses are directed.
The boolean selects the input bank, not a local learning signal. -/

namespace Research.Perception.RelaySymmetry

inductive Link where
  | feed (secondary : Bool)
  | recruit
  | reciprocal (fromBank : Bool)
  | recruitFrom (fromBank : Bool)
  | suppress (toBank : Bool)
  deriving DecidableEq, Fintype

abbrev Vertex (P K : Type*) := P ⊕ K ⊕ (Bool × P)
abbrev Contact (P : Type*) := Link × P

variable {P K : Type*}

def bank (side : Bool) (p : P) : Vertex P K := .inr (.inr (side,p))

/-- Each slot supplies two input contacts, one direct contact to a local
interneuron, and two contacts of each recurrent kind. Counts include
incidences even if the second destination coincides with the first. -/
theorem resources (P K : Type*) [Fintype P] [Fintype K] :
    Fintype.card (Vertex P K) = 3 * Fintype.card P + Fintype.card K ∧
    Fintype.card (Contact P) = 9 * Fintype.card P := by
  have n : Fintype.card Link = 9 := by decide
  simp [Vertex, Contact, n]
  omega

theorem experiment_budget :
    Fintype.card (Vertex (Fin 384) (Fin 96)) = 1248 ∧
    Fintype.card (Contact (Fin 384)) = 3456 := by
  have h := resources (Fin 384) (Fin 96)
  rw [h.1, h.2, Fintype.card_fin, Fintype.card_fin]
  exact ⟨rfl,rfl⟩

def flip : Vertex P K → Vertex P K
  | .inl p => .inl p
  | .inr (.inl k) => .inr (.inl k)
  | .inr (.inr (b,p)) => bank (!b) p

theorem involution : Function.Involutive (flip (P:=P) (K:=K)) := by
  rintro (p|k|⟨b,p⟩)
  · rfl
  · rfl
  · cases b <;> rfl

def reverseLink : Link → Link
  | .feed k => .feed k
  | .recruit => .recruit
  | .reciprocal b => .reciprocal (!b)
  | .recruitFrom b => .recruitFrom (!b)
  | .suppress b => .suppress (!b)

def paired : Equiv.Perm (Contact P) where
  toFun e := (reverseLink e.1,e.2)
  invFun e := (reverseLink e.1,e.2)
  left_inv := by rintro ⟨l,p⟩; cases l <;> simp [reverseLink]
  right_inv := by rintro ⟨l,p⟩; cases l <;> simp [reverseLink]

variable (other : P → P) (tile : P → K)

def source : Contact P → Vertex P K
  | (.feed _, p) => .inl p
  | (.recruit, p) => .inl p
  | (.reciprocal b, p) => bank b p
  | (.recruitFrom b, p) => bank b p
  | (.suppress _, p) => .inr (.inl (tile p))

def target (route : Bool) : Contact P → Vertex P K
  | (.feed false,p) => bank route p
  | (.feed true,p) => bank route (other p)
  | (.recruit,p) => .inr (.inl (tile p))
  | (.reciprocal b,p) => bank (!b) p
  | (.recruitFrom _,p) => .inr (.inl (tile p))
  | (.suppress b,p) => bank b p

theorem mirror_source (edge : Contact P) :
    source tile (paired edge) = flip (source tile edge) := by
  rcases edge with ⟨l,p⟩
  cases l <;> rfl

theorem mirror_target (side : Bool) (edge : Contact P) :
    target other tile (!side) (paired edge) = flip (target other tile side edge) := by
  rcases edge with ⟨l,p⟩
  cases l with
  | feed k => cases k <;> rfl
  | _ => rfl

section Distance

abbrev Point := ℝ × ℝ × ℝ
def reflect (x : Point) : Point := (x.1,x.2.1,-x.2.2)
noncomputable def separation (x y : Point) : ℝ :=
  Real.sqrt ((x.1-y.1)^2 + (x.2.1-y.2.1)^2 + (x.2.2-y.2.2)^2)

theorem isometry (x y : Point) : separation (reflect x) (reflect y) = separation x y := by
  unfold separation reflect
  congr 1
  dsimp
  ring

theorem mirror_distance (pos : Vertex P K → Point)
    (symmetric : ∀ v, pos (flip v) = reflect (pos v)) (side : Bool) (e : Contact P) :
    separation (pos (source tile (paired e))) (pos (target other tile (!side) (paired e))) =
      separation (pos (source tile e)) (pos (target other tile side e)) := by
  rw [mirror_source, mirror_target, symmetric, symmetric, isometry]

end Distance

section Dynamics

variable [Fintype P] [DecidableEq P] [DecidableEq K]
variable {Z M : Type*} [AddCommMonoid M]

/-- At time t each edge contributes to its destination only. The state may
contain history needed to compute delayed signals. Addition must commute. -/
def incoming (emit : ℕ → Contact P → Z → M)
    (side : Bool) (t : ℕ) (state : Vertex P K → Z) (v : Vertex P K) : M :=
  ∑ e, if target other tile side e = v then emit t e (state (source tile e)) else 0

def follows (emit : ℕ → Contact P → Z → M) (step : ℕ → Vertex P K → Z → M → Z)
    (side : Bool) (state : ℕ → Vertex P K → Z) : Prop :=
  ∀ t v, state (t+1) v = step t v (state t v) (incoming other tile emit side t (state t) v)

variable {emit emitR : ℕ → Contact P → Z → M} {step : ℕ → Vertex P K → Z → M → Z}

theorem mirror_incoming (sameEdge : ∀ t e, emitR t (paired e) = emit t e)
    (side : Bool) (t : ℕ) (x y : Vertex P K → Z)
    (prior : ∀ v, y (flip v) = x v) (v : Vertex P K) :
    incoming other tile emitR (!side) t y (flip v) = incoming other tile emit side t x v := by
  unfold incoming
  rw [← Equiv.sum_comp paired]
  apply Finset.sum_congr rfl
  intro e _
  rw [mirror_target, mirror_source, prior, sameEdge]
  simp only [involution.injective.eq_iff]

/-- Only under explicit local symmetry, matching inputs and matching starts
does switching the input bank exchange the complete trajectories. -/
theorem mirror_trajectory (sameEdge : ∀ t e, emitR t (paired e) = emit t e)
    (sameCell : ∀ t v, step t (flip v) = step t v) {side : Bool}
    {x y : ℕ → Vertex P K → Z}
    (direct : follows other tile emit step side x)
    (routed : follows other tile emitR step (!side) y)
    (start : ∀ v, y 0 (flip v) = x 0 v) (t : ℕ) (v : Vertex P K) :
    y t (flip v) = x t v := by
  induction t generalizing v with
  | zero => exact start v
  | succ t ih =>
    rw [routed, direct, sameCell, ih, mirror_incoming other tile sameEdge side t _ _ ih]

end Dynamics

variable {Z M : Type*} [Zero M]

def history (state : ℕ → Vertex P K → Z) (side : Bool) : ℕ → P → Z :=
  fun t p => state t (bank side p)

/-- The observer is held fixed across banks. Any time binning or decision
using only the history of the specified bank obeys the exchange. -/
theorem observation_exchange {Y : Type*} (read : (ℕ → P → Z) → Y)
    {x y : ℕ → Vertex P K → Z} (mirror : ∀ t v, y t (flip v) = x t v) :
    read (history y false) = read (history x true) ∧
    read (history y true) = read (history x false) := by
  constructor
  · exact congrArg read (funext fun t => funext fun p => mirror t (bank true p))
  · exact congrArg read (funext fun t => funext fun p => mirror t (bank false p))

def cut (mask : Contact P → Bool) (out : ℕ → Contact P → Z → M)
    (t : ℕ) (e : Contact P) (z : Z) := if mask e then 0 else out t e z

theorem mirrored_cut {emit emitR : ℕ → Contact P → Z → M}
    (sameEdge : ∀ t e, emitR t (paired e) = emit t e)
    (a b : Contact P → Bool) (masks : ∀ e, b (paired e) = a e) :
    ∀ t e, cut b emitR t (paired e) = cut a emit t e := by
  intro t e
  funext z
  rw [cut, cut, masks, sameEdge]

/-- Keeping exactly one and the same directed contact blocked in each
configuration is insufficient to establish the required pairing. -/
theorem equal_cuts_unpaired :
    ∃ mask : Contact Unit → Bool,
      (Finset.univ.filter fun e => mask e).card = 1 ∧ ¬ ∀ e, mask (paired e) = mask e := by
  refine ⟨fun e => decide (e = (.reciprocal false,())), ?_, ?_⟩
  · decide
  · intro h
    have := h (.reciprocal false,())
    contradiction

end Research.Perception.RelaySymmetry
