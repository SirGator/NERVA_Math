import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A single readout cell in the normalized delta circuit.
Each index is a sensory channel with unit activity or silence. The effective
weight is excitatory magnitude minus inhibitory magnitude. The theorem is
for rational arithmetic, an isolated subthreshold volley and no clipping.
No claim is made about labels, receptor selectivity or unseen tasks.
-/
namespace Research.FastMemory

variable {ι : Type} [DecidableEq ι]

def drive (w : ι → ℚ) (q : Finset ι) : ℚ := ∑ i ∈ q, w i

def write (w : ι → ℚ) (s : Finset ι) (target : ℚ) (i : ι) : ℚ :=
  w i + if i ∈ s then (target - drive w s) / s.card else 0

/-- Only active inputs shared with the new key contribute to interference. -/
theorem interference (w : ι → ℚ) (s q : Finset ι) (t : ℚ) :
    drive (write w s t) q =
      drive w q + ((q ∩ s).card : ℚ) * ((t - drive w s) / s.card) := by
  unfold drive write
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp [Finset.filter_mem_eq_inter, drive]

/-- One write overwrites even a long history at the same nonempty key. -/
theorem overwrite (w : ι → ℚ) (s : Finset ι) (t : ℚ) (h : s.Nonempty) :
    drive (write w s t) s = t := by
  have hn : (s.card : ℚ) ≠ 0 := by exact_mod_cast h.card_ne_zero
  rw [interference, Finset.inter_self, mul_div_cancel₀ _ hn]
  ring

theorem untouched (w : ι → ℚ) (s q : Finset ι) (t : ℚ) (h : Disjoint q s) :
    drive (write w s t) q = drive w q := by
  rw [interference, Finset.disjoint_iff_inter_eq_empty.mp h]
  simp

/-- Two alternating demonstrations. If q was correct before the pair,
it is correct again at the end. The error on s shrinks by the product
of the two fractional overlaps. This is not a many-key guarantee. -/
theorem alternating (w : ι → ℚ) (s q : Finset ι) (u v : ℚ)
    (hs : s.Nonempty) (hq : q.Nonempty) (correct : drive w q = v) :
    let updated := write (write w s u) q v
    drive updated q = v ∧
    drive updated s - u =
      ((s ∩ q).card / (q.card : ℚ)) * ((q ∩ s).card / (s.card : ℚ)) *
        (drive w s - u) := by
  intro updated
  refine ⟨overwrite _ q v hq, ?_⟩
  unfold updated
  rw [interference, overwrite w s u hs, interference, correct]
  ring

theorem overlap_example :
    (59 / 80 : ℚ) * (59 / 80) = 3481 / 6400 ∧
      (3481 / 6400 : ℚ) < 55 / 100 := by norm_num

/-- Even if each measured voltage has additive error ε, no runner-up
can tie the replayed unit target when ε < 1/2. -/
theorem replay_margin (w z : ι → ℚ) (s : Finset ι) (hs : s.Nonempty)
    {a b ε : ℚ} (small : 2 * ε < 1)
    (left : drive (write w s 1) s - ε ≤ a)
    (right : b ≤ drive (write z s 0) s + ε) :
    b < a ∧ 0 < a := by
  rw [overwrite _ _ _ hs] at left right
  constructor <;> linarith

/-- A fixed margin survives perturbations whose combined size is smaller. -/
theorem winner_survives {a b d₁ d₂ ε : ℚ}
    (margin : 2 * ε < a - b) (left : -ε ≤ d₁) (right : d₂ ≤ ε) :
    b + d₂ < a + d₁ := by
  linarith

/-- A second label for an overlapping key need not preserve an old one.
The old key has one channel and is a strict subset of the new key. -/
theorem explicit_interference :
    let a : Finset Nat := {0}
    let b : Finset Nat := {0, 1}
    let w := write (fun _ => 0) a 1
    drive w a = 1 ∧ drive (write w b (-1)) a = 0 := by
  norm_num [write, drive, Finset.sum_pair]

/-- Without a bias, a linear margin cannot change sign when two
independently positive disjoint patterns are presented together. -/
theorem superposition_limit (w : ι → ℚ) (a b : Finset ι) (h : Disjoint a b)
    (ha : 0 < drive w a) (hb : 0 < drive w b) : 0 < drive w (a ∪ b) := by
  unfold drive at *
  rw [Finset.sum_union h]
  exact add_pos ha hb

/-- The auxiliary cell gets one unit per active presynaptic input. -/
theorem pair_gate (a b : Bool) :
    ((if a then 1 else 0 : ℚ) + (if b then 1 else 0) ≥ 3/2) ↔
      a = true ∧ b = true := by
  cases a <;> cases b <;> norm_num

/-- This sign pattern becomes representable. It does not imply the
training rule has found the coefficients. -/
theorem pair_expressivity (a b : Bool) (someInput : a = true ∨ b = true) :
    let m := (if a then 1 else 0 : ℚ) + (if b then 1 else 0) -
        (if a && b then 3 else 0)
    (a = true ∧ b = true → m < 0) ∧ (a ≠ b → 0 < m) := by
  cases a <;> cases b <;> norm_num at *

/-- Identical codes give the same deterministic choice. This also applies
to an arbitrarily large downstream readout with fixed state. -/
theorem collision {X C Y : Type} (encode : X → C) (predict : C → Y)
    {x y : X} {a b : Y} (equal : encode x = encode y) (distinct : a ≠ b) :
    ¬ (predict (encode x) = a ∧ predict (encode y) = b) := by
  intro h
  exact distinct (h.1.symm.trans ((congrArg predict equal).trans h.2))

/-! ## Discrete feedback after a sequence of edits
The binding layer supplies one isolated channel per (state, operation).
The comparison table is a specification only. The decoder sees voltages. -/
section Paths

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def unitSignal (destination : Option S) (p : S) : ℚ :=
  if destination = some p then 1 else 0

def teach (w : S → S × A → ℚ) (rule : (S × A) × S) (p : S) : S × A → ℚ :=
  write (w p) {rule.1} (unitSignal (some rule.2) p)

def edit (table : S × A → Option S) (rule : (S × A) × S) (k : S × A) : Option S :=
  if k = rule.1 then some rule.2 else table k

def encodes (w : S → S × A → ℚ) (table : S × A → Option S) : Prop :=
  ∀ k p, drive (w p) {k} = unitSignal (table k) p

theorem single_edit {w : S → S × A → ℚ} {t : S × A → Option S}
    (h : encodes w t) (r : (S × A) × S) : encodes (teach w r) (edit t r) := by
  intro k p
  by_cases hk : k = r.1
  · subst k
    simp only [edit, ite_true, teach]
    exact overwrite _ _ _ (Finset.singleton_nonempty _)
  · simp only [edit, ite_eq_right hk, teach]
    rw [untouched _ _ _ _ (by simpa using hk)]
    exact h k p

theorem learn_edits (rs : List ((S × A) × S)) {w : S → S × A → ℚ} {t : S × A → Option S}
    (h : encodes w t) : encodes (rs.foldl teach w) (rs.foldl edit t) := by
  induction rs generalizing w t with
  | nil => exact h
  | cons r rs ih => exact ih (single_edit h r)

def wins (v : S → ℚ) (p : S) : Prop := 0 < v p ∧ ∀ q, q ≠ p → v q < v p

open Classical in
noncomputable def decode (v : S → ℚ) : Option S :=
  if h : ∃ p, wins v p then some h.choose else none

theorem decode_unit (y : Option S) : decode (unitSignal y) = y := by
  cases y with
  | none =>
    have h : ¬ ∃ p, wins (unitSignal (none : Option S)) p := by
      rintro ⟨p, hp, _⟩
      simp [unitSignal] at hp
    exact dite_eq_right h
  | some p =>
    have h : ∃ q, wins (unitSignal (some p)) q := by
      refine ⟨p, by simp [unitSignal], ?_⟩
      intro q hq
      simp [unitSignal, Ne.symm hq]
    unfold decode
    rw [dite_eq_left h]
    have pos := h.choose_spec.1
    by_cases same : h.choose = p
    · exact congrArg some same
    · simp [unitSignal, Ne.symm same] at pos

def follow (next : S × A → Option S) (s : S) : List A → List S
  | [] => []
  | a :: rest => match next (s, a) with
    | none => []
    | some y => y :: follow next y rest

/-- At every step the next input state is the previous winner. Missing
keys give silence, so the two executions stop at the same prefix. -/
theorem feedback_exact (rs : List ((S × A) × S)) (s : S) (ops : List A) :
    let w := rs.foldl teach (fun _ _ => 0)
    follow (fun k => decode (fun p => drive (w p) {k})) s ops =
      follow (rs.foldl edit (fun _ => none)) s ops := by
  intro w
  have h : encodes w (rs.foldl edit (fun _ => none)) :=
    learn_edits rs (by intro k p; simp [unitSignal, drive])
  have same : (fun k => decode (fun p => drive (w p) {k})) =
      rs.foldl edit (fun _ => none) := by
    funext k
    simp_rw [h k]
    exact decode_unit _
  rw [same]

end Paths

/-! ## Local prediction from a hierarchy of observed suffixes
The real-valued optimizer supplies a positive escape factor. These
identities isolate what follows for a given direction of the update. -/
section Text
omit [DecidableEq ι]

/-- Keeping integer counts implements an error correction of size 1/(n+1). -/
theorem count_update (k n y : ℚ) (hn : 0 < n) :
    k / n + (y - k / n) / (n + 1) = (k + y) / (n + 1) := by
  have hn' : 0 < n + 1 := by linarith
  field_simp
  ring

def combine (g : ℚ) (f q : ι → ℚ) (i : ι) : ℚ := g * f i + (1 - g) * q i

/-- A strictly positive shorter model gives support even to unseen bytes. -/
theorem smoothed_distribution (alphabet : Finset ι) (f q : ι → ℚ) (g : ℚ)
    (hf : ∀ i, 0 ≤ f i) (hq : ∀ i, 0 < q i) (gf : 0 ≤ g) (gq : g < 1)
    (nf : drive f alphabet = 1) (nq : drive q alphabet = 1) :
    drive (combine g f q) alphabet = 1 ∧ ∀ i, 0 < combine g f q i := by
  constructor
  · unfold drive combine
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    unfold drive at nf nq
    rw [nf, nq]
    ring
  · intro i
    exact add_pos_of_nonneg_of_pos (mul_nonneg gf (hf i)) (mul_pos (sub_pos.mpr gq) (hq i))

/-- Descent in the escape factor when the local model is better,
ascent when it is worse. This compares one outcome with both component
predictions held fixed, not a population risk after retraining. -/
theorem local_gain (n t a b f q : ℚ) (hn : 0 < n) (ht : 0 < t)
    (ha : 0 < a) (hb : 0 < b) (direction : 0 ≤ (a-b)*(f-q)) :
    (n*f + t*a*q) / (n+t*a) ≤ (n*f + t*b*q) / (n+t*b) := by
  rw [div_le_div_iff₀ (add_pos hn (mul_pos ht ha)) (add_pos hn (mul_pos ht hb))]
  linarith only [mul_nonneg (mul_pos hn ht).le direction]

/-- Longest context first. The recursion computes shorter contexts first. -/
def nested (u : ℚ) : List (ℚ × ℚ) → ℚ
  | [] => u
  | (g, f) :: xs => g * f + (1 - g) * nested u xs

/-- The weights of the active layer distribute residual mass in
the opposite order, starting at the longest available context. -/
def deposit (u residual : ℚ) : List (ℚ × ℚ) → ℚ
  | [] => residual * u
  | (g, f) :: xs => residual * g * f + deposit u (residual * (1 - g)) xs

theorem allocation_exact (xs : List (ℚ × ℚ)) (u residual : ℚ) :
    deposit u residual xs = residual * nested u xs := by
  induction xs generalizing residual with
  | nil => rfl
  | cons gf xs ih =>
    rcases gf with ⟨g, f⟩
    rw [deposit, nested, ih]
    ring

end Text

section Suffixes
variable {B : Type}

/-- Every split point is counted separately, including overlapping matches. -/
def Occurrences (text needle : List B) :=
  {p : List B × List B // text = p.1 ++ needle ++ p.2}

def reversedHit {text needle : List B} (h : Occurrences text needle) :
    Occurrences text.reverse needle.reverse :=
  ⟨(h.val.2.reverse, h.val.1.reverse), by
    have eq := congrArg List.reverse h.property
    simpa [List.reverse_append, List.append_assoc] using eq⟩

/-- Every extension in the training stream has one matching preceding byte
in the reversed stream, and every such predecessor comes from an extension.
This measures occurrences, independently of any particular rank algorithm. -/
theorem continuation_bijection (text c : List B) (y : B) :
    Nonempty (Occurrences text (c ++ [y]) ≃ Occurrences text.reverse (y :: c.reverse)) := by
  have aux (needle : List B) :
      Nonempty (Occurrences text needle ≃ Occurrences text.reverse needle.reverse) := by
    refine ⟨⟨reversedHit, fun h => ⟨(h.val.2.reverse, h.val.1.reverse), ?_⟩, ?_, ?_⟩⟩
    · have eq := congrArg List.reverse h.property
      simpa [List.reverse_append, List.append_assoc] using eq
    · intro h
      apply Subtype.ext
      simp [reversedHit]
    · intro h
      apply Subtype.ext
      simp [reversedHit]
  simpa [List.reverse_append] using aux (c ++ [y])

end Suffixes

end Research.FastMemory
