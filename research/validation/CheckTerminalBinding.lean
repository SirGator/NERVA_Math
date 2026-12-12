import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic

/-! H128. First non-silent physical key per trial, with silence retained.
For a fixed text pair and checkpoint, the arm indices mean
  true/false: continued local learning and homeostasis / neither,
  true/false: aligned / crossed demonstrations.
In both fixed arms the forward history still advances. The contrast
tests the joint intervention, not either update rule on its own. -/
namespace Research.TerminalBinding

abbrev Key := Fin 29
abbrev Names := {z : Key × Key // z.1 ≠ z.2}
abbrev Tape := List (Option Key)

def first (xs : Tape) := xs.findSome? id

def mark (z : Names) (xs : Tape) : ℤ :=
  if first xs = some z.val.1 then 1 else if first xs = some z.val.2 then -1 else 0

/-- Two physical action histories, contents first and location second. -/
abbrev Pair := Tape × Tape
def score (z : Names) (r : Pair) : ℤ := mark z r.1 - mark z r.2

theorem range (z : Names) (r : Pair) : -2 ≤ score z r ∧ score z r ≤ 2 := by
  unfold score mark
  split_ifs <;> omega

theorem same_key (z : Names) (r : Pair) (h : first r.1 = first r.2) : score z r = 0 := by
  simp [score,mark,h]

theorem maximum (z : Names) (r : Pair) :
    score z r = 2 ↔ first r.1 = some z.val.1 ∧ first r.2 = some z.val.2 := by
  have ne := z.property
  unfold score mark
  split_ifs <;> grind

abbrev Results := Bool → Bool → Pair

def contrast (s : Bool → Bool → ℤ) :=
  (s true true - s true false) - (s false true - s false false)

def effect (z : Names) (r : Results) := contrast fun u a => score z (r u a)

theorem bounds (z : Names) (r : Results) : -8 ≤ effect z r ∧ effect z r ≤ 8 := by
  have aa := range z (r true true)
  have ac := range z (r true false)
  have fa := range z (r false true)
  have fc := range z (r false false)
  dsimp only [effect, contrast]
  omega

/-- Pure main effects cancel, even if the two fixed conditions differ. -/
theorem additive (s : Bool → Bool → ℤ) (base : ℤ) (update demo : Bool → ℤ)
    (separate : ∀ u a, s u a = base + update u + demo a) :
    contrast s = 0 := by
  simp only [contrast, separate]
  omega

def gain (z : Names) (pre post : Results) :=
  contrast fun u a => score z (post u a) - score z (pre u a)

theorem change (z : Names) (pre post : Results) :
    gain z pre post = effect z post - effect z pre := by
  dsimp only [gain, effect, contrast]
  omega

/-- At the common baseline the assignment has not yet been applied.
This applies separately to either follow-up checkpoint. -/
theorem common_start (z : Names) (pre post : Results)
    (same : ∀ u, pre u true = pre u false) :
    gain z pre post = effect z post ∧ -8 ≤ gain z pre post ∧ gain z pre post ≤ 8 := by
  have zero : effect z pre = 0 := by simp [effect,contrast,same]
  rw [change,zero,sub_zero]
  exact ⟨rfl,bounds z post⟩

theorem two_pairs (z : Names) (x y : Results) :
    -16 ≤ effect z x + effect z y ∧ effect z x + effect z y ≤ 16 := by
  have a := bounds z x
  have b := bounds z y
  omega

/-! A one-bit counterexample. A generic bright/dark trace samples the
last practice frame when updates are on. That incidental bit happens
to agree with the demo order. The initial bit is bright. The test readout
uses a single unrelated patch bit, and emits just one letter. -/
namespace Example

def labels : Names := ⟨(0,1), by decide⟩

def emit (trace patch : Bool) : Tape :=
  [none,some (if trace = patch then 0 else 1)]

def practice (aligned : Bool) :=
  (List.replicate 4 [aligned,!aligned,!aligned,aligned]).flatten

def lastBit (update : Bool) (images : List Bool) :=
  images.foldl (fun old pixel => if update then pixel else old) true

def trials (reversed : Bool) : Results := fun update aligned =>
  let trace := lastBit update (practice aligned)
  (emit trace (!reversed),emit trace reversed)

theorem balanced (aligned : Bool) :
    (practice aligned).count true = 8 ∧ (practice aligned).count false = 8 ∧
    lastBit true (practice aligned) = aligned ∧ lastBit false (practice aligned) = true := by
  cases aligned <;> decide

/-- Aligned performance never improves. Crossed performance drops.
Reversing the incidental test cue reverses the interaction. -/
theorem shortcut :
    effect labels (trials false) = 4 ∧ effect labels (trials true) = -4 ∧
    trials false true true = trials false false true ∧
    score labels (trials false true true) = 2 ∧ score labels (trials false true false) = -2 := by
  simp only [trials, (balanced _).2.2.1, (balanced _).2.2.2, effect, contrast]
  decide

end Example

/-! Exact reference under a single uniform renaming of all key labels.
The physical tapes, silences, assignments and checkpoints stay fixed.
Every event depending only on the two designated key identities can be
counted over 812 ordered pairs. No independence of trials is assumed. -/

theorem name_count : Fintype.card Names = 812 := by
  unfold Names
  rw [Fintype.card_subtype]
  have eq : (Finset.univ.filter (fun z : Key × Key => z.1 ≠ z.2)) =
      (Finset.univ : Finset Key).offDiag := by
    ext z
    simp
  rw [eq, Finset.offDiag_card]
  simp [Key]

abbrev Rename := Equiv.Perm Key

def relabel (e : Rename) : Equiv.Perm Names where
  toFun z := ⟨(e z.val.1,e z.val.2),e.injective.ne z.property⟩
  invFun z := ⟨(e.symm z.val.1,e.symm z.val.2),e.symm.injective.ne z.property⟩
  left_inv z := by simp
  right_inv z := by simp

theorem reach (x y : Names) : ∃ e : Rename, relabel e x = y := by
  let a := Equiv.swap x.val.1 y.val.1
  have one : a x.val.1 = y.val.1 := Equiv.swap_apply_left _ _
  have avoid : y.val.1 ≠ a x.val.2 := one ▸ a.injective.ne x.property
  let b := Equiv.swap (a x.val.2) y.val.2
  have keep : b y.val.1 = y.val.1 := Equiv.swap_apply_of_ne_of_ne avoid y.property
  have two : b (a x.val.2) = y.val.2 := Equiv.swap_apply_left _ _
  refine ⟨a.trans b, Subtype.ext ?_⟩
  exact Prod.ext ((congrArg b one).trans keep) two

/-- Precomposing a uniform renaming with a fixed one is a bijection. -/
theorem equal_totals (stat : Names → ℕ) (x y : Names) :
    (∑ e : Rename, stat (relabel e x)) = ∑ e : Rename, stat (relabel e y) := by
  obtain ⟨a,ha⟩ := reach x y
  subst y
  exact (Equiv.sum_comp (Equiv.mulRight a) (fun e => stat (relabel e x))).symm

theorem calibration (stat : Names → ℕ) (x : Names) :
    (∑ e : Rename, stat (relabel e x)) * 812 =
    (∑ y : Names, stat y) * Nat.factorial 29 := by
  calc
    _ = ∑ _y : Names, ∑ e : Rename, stat (relabel e x) := by
      rw [Finset.sum_const,Finset.card_univ,name_count,smul_eq_mul,Nat.mul_comm]
    _ = ∑ y : Names, ∑ e : Rename, stat (relabel e y) :=
      Finset.sum_congr rfl fun y _ => equal_totals stat x y
    _ = ∑ e : Rename, ∑ y : Names, stat (relabel e y) := Finset.sum_comm
    _ = ∑ _e : Rename, ∑ y : Names, stat y :=
      Finset.sum_congr rfl fun e _ => Equiv.sum_comp (relabel e) stat
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,smul_eq_mul,Nat.mul_comm]
      simp [Key]

/-- Any inclusive tail, e.g. for D or its absolute value on a fixed set
of tapes. Both sides retain ties at the cutoff. -/
theorem tail (stat : Names → ℤ) (x : Names) (cutoff : ℤ) :
    (Finset.univ.filter (fun e : Rename => cutoff ≤ stat (relabel e x))).card * 812 =
    (Finset.univ.filter (fun y : Names => cutoff ≤ stat y)).card * Nat.factorial 29 := by
  rw [Finset.card_filter, Finset.card_filter]
  exact calibration (fun y => if cutoff ≤ stat y then 1 else 0) x

def swap : Equiv.Perm Names where
  toFun z := ⟨z.val.swap,z.property.symm⟩
  invFun z := ⟨z.val.swap,z.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sign (z : Names) (r : Results) : effect (swap z) r = -effect z r := by
  have neg (t : Tape) : mark (swap z) t = -mark z t := by
    have ne := z.property
    simp only [mark,swap,Equiv.coe_fn_mk,Prod.fst_swap,Prod.snd_swap]
    split_ifs <;> grind
  simp only [effect, contrast, score, neg]
  omega

theorem centered (r : Results) : (∑ z : Names, effect z r) = 0 := by
  have eq := Equiv.sum_comp swap (fun z => effect z r)
  simp only [sign, Finset.sum_neg_distrib] at eq
  omega

end Research.TerminalBinding
