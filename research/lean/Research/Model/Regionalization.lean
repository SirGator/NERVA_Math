import Mathlib

/-!
Directed contacts (source → target), one protected incoming edge per cell.
The predicate local is an observer's partition. The decision rule sees
only scores. Separation, persistence and candidate supply are hypotheses.
-/
namespace Research.Regionalization

open Finset
variable {V : Type} [DecidableEq V]

def exchange (s : Finset V) (old fresh : V) := insert fresh (s.erase old)

theorem budget {s : Finset V} {old fresh : V} (ho : old ∈ s) (hf : fresh ∉ s) :
    (exchange s old fresh).card = s.card := by
  have hn : fresh ∉ s.erase old := fun h => hf (mem_of_mem_erase h)
  rw [exchange,card_insert_of_notMem hn,card_erase_of_mem ho]
  have := card_pos.mpr ⟨old,ho⟩
  omega

theorem keep_wire {s : Finset V} {old fresh p : V} (hp : p ∈ s) (hne : p ≠ old) :
    p ∈ exchange s old fresh :=
  mem_insert_of_mem (mem_erase.mpr ⟨hne,hp⟩)

theorem no_self {s : Finset V} {old fresh i : V} (hs : i ∉ s) (hf : i ≠ fresh) :
    i ∉ exchange s old fresh := by
  simp [exchange,hf,hs]

theorem sparse [Fintype V] (s : Finset V) (i : V)
    (h : s.card + 1 < Fintype.card V) : ∃ j, j ≠ i ∧ j ∉ s := by
  by_contra! hfull
  have hsub : univ ⊆ insert i s := fun j _ => mem_insert.mpr (or_iff_not_imp_left.mpr (hfull j))
  have hl := card_le_card hsub
  rw [card_univ] at hl
  have hu := card_insert_le i s
  omega

def edge (G : V → Finset V) (a b : V) := a ∈ G b

omit [DecidableEq V] in
theorem path (G : V → Finset V) (prev : V → V) (hp : ∀ i, prev i ∈ G i)
    (b : V) (k : ℕ) : Relation.ReflTransGen (edge G) (prev^[k] b) b := by
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Relation.ReflTransGen.head (hp _) ih

omit [DecidableEq V] in
theorem connected (G : V → Finset V) (prev : V → V) (hp : ∀ i, prev i ∈ G i)
    (cycle : ∀ a b, ∃ k : ℕ, prev^[k] b = a) (a b : V) :
    Relation.ReflTransGen (edge G) a b := by
  obtain ⟨k,rfl⟩ := cycle a b
  exact path G prev hp b k

omit [DecidableEq V] in
theorem across (G : V → Finset V) (prev : V → V) (hp : ∀ i, prev i ∈ G i)
    (cycle : ∀ a b, ∃ k : ℕ, prev^[k] b = a)
    (part : Set V) (a b : V) (ha : a ∉ part) (hb : b ∈ part) :
    ∃ i ∈ part, ∃ j ∈ G i, j ∉ part := by
  by_contra! closed
  obtain ⟨k,hk⟩ := cycle a b
  have inside (t : ℕ) : prev^[t] b ∈ part := by
    induction t with
    | zero => exact hb
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact closed _ ih _ (hp _)
  exact ha (hk ▸ inside k)

open Fin.NatCast in
theorem ring {n : ℕ} [NeZero n] (a b : Fin n) :
    ∃ k : ℕ, (fun x : Fin n => x - 1)^[k] b = a := by
  have move (t : ℕ) : (fun x : Fin n => x - 1)^[t] b = b - (t : Fin n) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      push_cast
      abel
  refine ⟨(b-a).val,?_⟩
  rw [move,Fin.cast_val_eq_self]
  abel

theorem ring_index {n : ℕ} [NeZero n] (b : Fin n) :
    (b - 1).val = (b.val + n - 1) % n := by
  by_cases h : n = 1
  · subst n
    simp
  · have hh : 1 < n := by have := NeZero.ne n; omega
    rw [Fin.sub_def]
    simp [Nat.mod_eq_of_lt hh, Nat.add_sub_assoc (Nat.le_of_lt hh)]
    rw [Nat.add_comm]

section Selectivity
variable (same : V → Prop) [DecidablePred same]

def outside (s : Finset V) := (s.filter fun v => ¬ same v).card

theorem progress {s : Finset V} {old fresh : V}
    (ho : old ∈ s) (h : ¬ same old) (hf : same fresh) :
    outside same (exchange s old fresh) + 1 = outside same s := by
  have hh : old ∈ s.filter (fun v => ¬ same v) := mem_filter.mpr ⟨ho,h⟩
  have he : (exchange s old fresh).filter (fun v => ¬ same v) =
      (s.filter fun v => ¬ same v).erase old := by
    ext x
    by_cases hx : x = fresh
    · subst x
      simp [exchange,hf]
    · simp [exchange,hx,and_assoc]
  unfold outside
  rw [he,card_erase_of_mem hh]
  have := card_pos.mpr ⟨old,hh⟩
  omega

theorem retain {s : Finset V} {old fresh : V}
    (ho : old ∈ s) (hf : fresh ∉ s) (hs : same old → same fresh) :
    outside same (exchange s old fresh) ≤ outside same s := by
  by_cases hn : same fresh
  · apply card_le_card
    intro x hx
    rcases mem_filter.mp hx with ⟨hx,h⟩
    exact mem_filter.mpr ⟨mem_of_mem_erase ((mem_insert.mp hx).resolve_left
      (fun he => h (he.symm ▸ hn))),h⟩
  · have hh : old ∈ s.filter (fun v => ¬ same v) := mem_filter.mpr ⟨ho,mt hs hn⟩
    have he : (exchange s old fresh).filter (fun v => ¬ same v) =
        exchange (s.filter fun v => ¬ same v) old fresh := by
      ext x
      by_cases hx : x = fresh
      · subst x
        simp [exchange,hn]
      · simp [exchange,hx,and_assoc]
    unfold outside
    rw [he,budget hh (fun h => hf (mem_filter.mp h).1)]

def accepts (incumbent confidence offer : ℤ) := max 0 (incumbent + 8 * confidence) < offer

theorem barrier (x c y : ℤ) : accepts x c y ↔ 0 < y ∧ x + 8*c < y := max_lt_iff

theorem preserve {x c y : ℤ} (h : y - x ≤ 8*c) : ¬ accepts x c y := by
  rw [barrier]
  omega

theorem replace {x c y : ℤ} (hc : c ≤ 6) (hy : 0 < y) (gap : x + 48 < y) :
    accepts x c y := by
  rw [barrier]
  omega

theorem stable {s : Finset V} {old fresh : V} {x y c : ℤ}
    (ho : old ∈ s) (hf : fresh ∉ s)
    (sep : same old → ¬ same fresh → y - x ≤ 8*c) (step : accepts x c y) :
    outside same (exchange s old fresh) ≤ outside same s := by
  apply retain same ho hf
  intro hi
  by_contra hn
  exact preserve (sep hi hn) step

theorem saturation (m : ℕ → ℕ) (floor : ℕ)
    (supply : ∀ t, floor < m t → m (t+1) < m t)
    (keep : ∀ t, m t ≤ floor → m (t+1) ≤ floor) (t : ℕ) :
    m t ≤ floor + (m 0 - floor - t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : floor < m t
    · have := supply t h
      omega
    · have := keep t (le_of_not_gt h)
      omega

theorem reaches_floor (m : ℕ → ℕ) (floor : ℕ)
    (supply : ∀ t, floor < m t → m (t+1) < m t)
    (keep : ∀ t, m t ≤ floor → m (t+1) ≤ floor)
    (lower : ∀ t, floor ≤ m t) (t : ℕ) (ht : m 0 - floor ≤ t) : m t = floor := by
  have := saturation m floor supply keep t
  have := lower t
  omega

end Selectivity

/-- Effects concern exact counts. Four equally frequent families, one against three. -/
def contrast (targetControl targetCut othersControl othersCut : ℤ) :=
  3 * (targetControl - targetCut) - (othersControl - othersCut)

theorem selective (a b c d : ℤ) : 0 < contrast a b c d ↔ c - d < 3*(a-b) := by
  unfold contrast
  omega

theorem uniform_cost (a b c d : ℤ) (h : c-d = 3*(a-b)) : contrast a b c d = 0 := by
  unfold contrast
  omega

omit [DecidableEq V] in
theorem wiring_alone (G : V → Finset V) (read : (V → Finset V) → ℤ)
    (flat : ∀ H, read H = read G) (H : V → Finset V) :
    contrast (read G) (read H) (3*read G) (3*read H) = 0 := by
  rw [flat H]
  simp [contrast]

theorem opposite_sign : contrast 16 10 48 45 > 0 ∧ contrast 16 15 48 30 < 0 := by
  decide

/-- A differential loss for each of two groups rules out a purely additive
combination of group cost and family difficulty for this loss matrix. -/
def crossed (M : Bool → Bool → ℤ) := M false true < M false false ∧ M true false < M true true

theorem nonadditive {M : Bool → Bool → ℤ} (h : crossed M) :
    ¬ ∃ g f : Bool → ℤ, ∀ i j, M i j = g i + f j := by
  rintro ⟨g,f,hm⟩
  unfold crossed at h
  simp only [hm] at h
  omega

theorem crossed_total {M : Bool → Bool → ℤ} (h : crossed M) :
    M false true + M true false < M false false + M true true :=
  add_lt_add h.1 h.2

theorem total_insufficient : ∃ M : Bool → Bool → ℤ,
    M false true + M true false < M false false + M true true ∧ ¬ crossed M := by
  refine ⟨fun i j => if i || j then 0 else 1,?_⟩
  unfold crossed
  decide

end Research.Regionalization
