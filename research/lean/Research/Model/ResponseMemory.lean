import Research.Model.ContinualReader
import Mathlib.Data.Fintype.Pigeonhole

/-!
A finite response has one address per value occurrence. The per-step drive may
depend on the entire history. The most recent choice is at the head of the list.
The threshold below is sharp for arbitrary bounded drives and arbitrary ties.
-/

namespace Research.ResponseMemory

variable {A : Type} [DecidableEq A] {x y : A} {h : List A} {r g e : ℚ}
  {d : A → ℚ} {n : ℕ}

def trace (r : ℚ) (x : A) : List A → ℚ
  | [] => 0
  | y :: h => r * ((if x = y then 1 else 0) + trace r x h)

def Bounded (e : ℚ) (d : A → ℚ) : Prop := ∀ j, -e ≤ d j ∧ d j ≤ 1 + e

def score (r g : ℚ) (h : List A) (d : A → ℚ) (x : A) := d x - g * trace r x h

def Winner (r g : ℚ) (h : List A) (d : A → ℚ) (x : A) : Prop :=
  ∀ j, score r g h d j ≤ score r g h d x

def FreshWinner (h : List A) (d : A → ℚ) (x : A) : Prop :=
  x ∉ h ∧ ∀ j, j ∉ h → d j ≤ d x

theorem trace_nonneg (hr : 0 ≤ r) (x : A) (h : List A) : 0 ≤ trace r x h := by
  induction h with
  | nil => simp [trace]
  | cons y h ih =>
    rw [trace]
    exact mul_nonneg hr (add_nonneg (by split <;> norm_num) ih)

theorem trace_fresh (hf : x ∉ h) (r : ℚ) : trace r x h = 0 := by
  induction h with
  | nil => rfl
  | cons y h ih =>
    simp only [List.mem_cons, not_or] at hf
    simp [trace, hf.1, ih hf.2]

theorem trace_visit (hr : 0 ≤ r) (h1 : r ≤ 1) (hm : x ∈ h) :
    r ^ h.length ≤ trace r x h := by
  induction h with
  | nil => simp at hm
  | cons y h ih =>
    rw [List.length_cons, pow_succ', trace]
    apply mul_le_mul_of_nonneg_left _ hr
    by_cases he : x = y
    · rw [ite_eq_left he]
      exact le_trans (pow_le_one₀ hr h1) (le_add_of_nonneg_right (trace_nonneg hr x h))
    · rw [ite_eq_right he, zero_add]
      exact ih ((List.mem_cons.mp hm).resolve_left he)

theorem trace_pos_iff (hr : 0 < r) (h1 : r ≤ 1) :
    0 < trace r x h ↔ x ∈ h := by
  constructor
  · intro hp
    by_contra hf
    exact (ne_of_gt hp) (trace_fresh hf r)
  · intro hm
    exact lt_of_lt_of_le (pow_pos hr _) (trace_visit hr.le h1 hm)

theorem trace_oldest (hf : x ∉ h) (r : ℚ) :
    trace r x (h ++ [x]) = r ^ (h.length + 1) := by
  induction h with
  | nil => simp [trace]
  | cons y h ih =>
    simp only [List.mem_cons, not_or] at hf
    rw [List.cons_append, trace, ite_eq_right hf.1, zero_add, ih hf.2, List.length_cons,
      pow_succ' r (h.length + 1)]

theorem fresh_score (hf : x ∉ h) (r g : ℚ) (d : A → ℚ) : score r g h d x = d x := by
  simp [score, trace_fresh hf r]

theorem visited_score_le (hr : 0 ≤ r) (h1 : r ≤ 1) (hg : 0 ≤ g) (hd : Bounded e d)
    (hlen : h.length ≤ n) (hm : x ∈ h) : score r g h d x ≤ 1 + e - g * r ^ n := by
  have ht := le_trans (pow_le_pow_of_le_one hr h1 hlen) (trace_visit hr h1 hm)
  exact sub_le_sub (hd x).2 (mul_le_mul_of_nonneg_left ht hg)

theorem separation (hr : 0 ≤ r) (h1 : r ≤ 1) (hg : 0 ≤ g) (hd : Bounded e d)
    (hlen : h.length ≤ n) (gap : 1 + 2 * e < g * r ^ n) (hm : x ∈ h) (hf : y ∉ h) :
    score r g h d x < score r g h d y := by
  rw [fresh_score hf]
  have hx := visited_score_le hr h1 hg hd hlen hm
  linarith [(hd y).1]

theorem winner_iff (hr : 0 ≤ r) (h1 : r ≤ 1) (hg : 0 ≤ g) (hd : Bounded e d)
    (hlen : h.length ≤ n) (gap : 1 + 2 * e < g * r ^ n) (free : ∃ j, j ∉ h) :
    Winner r g h d x ↔ FreshWinner h d x := by
  constructor
  · intro hw
    obtain ⟨j, hj⟩ := free
    have hx : x ∉ h := fun hm => (separation hr h1 hg hd hlen gap hm hj).not_ge (hw j)
    exact ⟨hx, fun i hi => by simpa only [fresh_score hi, fresh_score hx] using hw i⟩
  · rintro ⟨hx, hw⟩ j
    by_cases hm : j ∈ h
    · exact (separation hr h1 hg hd hlen gap hm hx).le
    · rw [fresh_score hx, fresh_score hm]
      exact hw j hm

/-- All ties must be safe, even on a previously correct history. -/
def Safe (r g e : ℚ) (n : ℕ) : Prop :=
  ∀ (h : List ℕ) (d : ℕ → ℚ) (i : ℕ), h.Nodup → h.length ≤ n →
    Bounded e d → Winner r g h d i → i ∉ h

theorem safe_of_gap (hr : 0 ≤ r) (h1 : r ≤ 1) (hg : 0 ≤ g)
    (gap : 1 + 2 * e < g * r ^ n) : Safe r g e n := by
  intro h d i _ hlen hd hw hm
  have hf : h.sum + 1 ∉ h := by
    intro ht
    have hh := List.single_le_sum (l := h) (fun _ _ => Nat.zero_le _) _ ht
    simp at hh
  exact (separation hr h1 hg hd hlen gap hm hf).not_ge (hw _)

def peak (e : ℚ) (m j : ℕ) : ℚ := if j = m then 1 + e else -e

theorem peak_bounded (he : 0 ≤ e) (m : ℕ) : Bounded e (peak e m) := by
  intro j
  unfold peak
  split <;> constructor <;> linarith

theorem peak_winner (hr : 0 ≤ r) (hg : 0 ≤ g) (m : ℕ)
    (small : g * r ^ (m+1) ≤ 1 + 2 * e) :
    Winner r g (List.range (m+1)) (peak e m) m := by
  intro j
  by_cases he : j = m
  · subst j
    exact le_rfl
  · have ht : trace r m (List.range (m+1)) = r ^ (m+1) := by
      rw [List.range_succ, trace_oldest (by simp), List.length_range]
    unfold score
    rw [ht]
    simp only [peak, ite_eq_right he, ite_true]
    linarith [mul_nonneg hg (trace_nonneg hr j (List.range (m+1)))]

theorem gap_necessary (hr : 0 ≤ r) (hg : 0 ≤ g) (he : 0 ≤ e)
    (hn : 0 < n) (hs : Safe r g e n) : 1 + 2 * e < g * r ^ n := by
  cases n with
  | zero => omega
  | succ m =>
    by_contra! hsmall
    exact hs _ _ m List.nodup_range (by simp) (peak_bounded he m)
      (peak_winner hr hg m hsmall) (by simp)

theorem safe_iff (hr : 0 ≤ r) (h1 : r ≤ 1) (hg : 0 ≤ g) (he : 0 ≤ e) (hn : 0 < n) :
    Safe r g e n ↔ 1 + 2 * e < g * r ^ n :=
  ⟨gap_necessary hr hg he hn, safe_of_gap hr h1 hg⟩

theorem tie_unsafe (hr : 0 ≤ r) (hg : 0 ≤ g) (he : 0 ≤ e) (hn : 0 < n)
    (tie : g * r ^ n = 1 + 2 * e) : ¬ Safe r g e n :=
  fun hs => (gap_necessary hr hg he hn hs).ne tie.symm

theorem safe_shorter (hs : Safe r g e n) {m : ℕ} (hm : m ≤ n) : Safe r g e m :=
  fun l f j nd len => hs l f j nd (len.trans hm)

theorem safe_zero (r g e : ℚ) : Safe r g e 0 := by
  intro l _ _ _ hl
  simp at hl
  simp [hl]

theorem safe_stronger {r' g' e' : ℚ} (hr : 0 ≤ r) (hr' : r ≤ r') (hr1 : r' ≤ 1) (hg : 0 ≤ g)
    (hg' : g ≤ g') (he : 0 ≤ e) (he' : e' ≤ e) (hs : Safe r g e n) :
    Safe r' g' e' n := by
  by_cases hn : n = 0
  · subst n
    exact safe_zero _ _ _
  apply safe_of_gap (hr.trans hr') hr1 (hg.trans hg')
  have hp := gap_necessary hr hg he (Nat.pos_of_ne_zero hn) hs
  have hm := mul_le_mul hg' (pow_le_pow_left₀ hr hr' n) (pow_nonneg hr n) (hg.trans hg')
  linarith

theorem long_gap (hr : 15/16 ≤ r) : 1 + 2 * (9/100 : ℚ) < 2 * r ^ 8 := by
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 15/16) hr 8
  norm_num at hpow
  linarith

theorem ideal_boundary : Safe (15/16) 2 0 10 ∧ ¬ Safe (15/16) 2 0 11 := by
  constructor
  · exact safe_of_gap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro hs
    have := gap_necessary (by norm_num) (by norm_num) (by norm_num) (by decide) hs
    norm_num at this

theorem short_unsafe (hr : 0 ≤ r) (hsmall : r ≤ 5/8) : ¬ Safe r 2 0 2 := by
  intro hs
  have hp := gap_necessary hr (by norm_num) (by norm_num) (by decide) hs
  have hm := pow_le_pow_left₀ hr hsmall 2
  norm_num at hp hm
  linarith

/-- Each constructor records one selection, newest first. -/
inductive Run (r g e : ℚ) : List A → Prop
  | nil : Run r g e []
  | cons {x : A} {h : List A} (d : A → ℚ) (prev : Run r g e h)
      (hd : Bounded e d) (hw : Winner r g h d x) : Run r g e (x :: h)

variable [Fintype A]

theorem free_address (hlen : h.length < Fintype.card A) : ∃ j, j ∉ h := by
  have hc : h.toFinset.card < (Finset.univ : Finset A).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt (List.toFinset_card_le h) hlen
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨j, by simpa using hj⟩

theorem run_nodup (hr : 0 ≤ r) (h1 : r ≤ 1) (hg : 0 ≤ g)
    (gap : 1 + 2 * e < g * r ^ n) (run : Run r g e h)
    (len : h.length ≤ Fintype.card A) (budget : h.length ≤ n+1) : h.Nodup := by
  induction run with
  | nil => simp
  | @cons x h d prev hd hw ih =>
    rw [List.length_cons] at len budget
    have fresh := (winner_iff hr h1 hg hd (Nat.le_of_succ_le_succ budget) gap
      (free_address len)).mp hw
    exact List.nodup_cons.mpr ⟨fresh.1, ih (by omega) (by omega)⟩

theorem full_set (nd : h.Nodup) (len : h.length = Fintype.card A) :
    h.toFinset = Finset.univ :=
  Finset.eq_univ_of_card _ ((List.toFinset_card_of_nodup nd).trans len)

theorem run_complete (hr : 0 ≤ r) (h1 : r ≤ 1) (hg : 0 ≤ g)
    (gap : 1 + 2 * e < g * r ^ n) (run : Run r g e h)
    (len : h.length = Fintype.card A) (budget : Fintype.card A ≤ n+1) :
    h.Nodup ∧ ∀ j, j ∈ h := by
  have nd := run_nodup hr h1 hg gap run len.le (len.le.trans budget)
  exact ⟨nd, fun j => List.mem_toFinset.mp (by rw [full_set nd len]; simp)⟩

theorem run_perm (hr : 0 ≤ r) (h1 : r ≤ 1) (hg : 0 ≤ g)
    (gap : 1 + 2 * e < g * r ^ n) (run : Run r g e h)
    (len : h.length = Fintype.card A) (budget : Fintype.card A ≤ n+1)
    {l : List A} (nd : l.Nodup) (all : ∀ j, j ∈ l) : h.Perm l := by
  obtain ⟨hh, ha⟩ := run_complete hr h1 hg gap run len budget
  exact (List.perm_ext_iff_of_nodup hh nd).mpr (fun j => iff_of_true (ha j) (all j))

theorem copy_perm {B : Type} (value : A → B) (hr : 0 ≤ r) (h1 : r ≤ 1) (hg : 0 ≤ g)
    (gap : 1 + 2 * e < g * r ^ n) (run : Run r g e h)
    (len : h.length = Fintype.card A) (budget : Fintype.card A ≤ n+1)
    {l : List A} (nd : l.Nodup) (all : ∀ j, j ∈ l) :
    (h.reverse.map value).Perm (l.map value) :=
  ((List.reverse_perm h).trans (run_perm hr h1 hg gap run len budget nd all)).map value

theorem response_nine (hr : 15/16 ≤ r) (h1 : r ≤ 1) (run : Run r 2 (9/100) h)
    (len : h.length = Fintype.card A) (budget : Fintype.card A ≤ 9) :
    h.Nodup ∧ ∀ j, j ∈ h :=
  run_complete (by linarith) h1 (by norm_num) (long_gap hr) run len budget

theorem past_capacity (len : Fintype.card A < h.length) : ¬h.Nodup := by
  intro nd
  have hc := Finset.card_le_univ h.toFinset
  rw [List.toFinset_card_of_nodup nd] at hc
  exact len.not_ge hc

theorem role_ambiguity :
    ∃ (l w : List Bool) (v : Bool → ℕ), l.Nodup ∧ l.Perm w ∧
      v false ≠ v true ∧ l.map v ≠ w.map v := by
  exact ⟨[false, true], [true, false], fun b => if b then 1 else 0,
    by decide, List.Perm.swap _ _ _, by decide, by decide⟩

end Research.ResponseMemory
