module

public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-! A per-address spike train, newest event first. Read errors are additive
at query time. No rounding errors are injected into the recurrence. -/
namespace Research.AnswerMemory

def history (r : ℚ) : List Bool → ℚ
  | [] => 0
  | b :: t => (if b then 1 else 0) + r * history r t

def recent (r ε k : ℚ) : Prop :=
  ∀ (t : List Bool) (x : ℚ), -ε ≤ x → x ≤ ε →
    history r (false :: t) + x < k ∧ k ≤ history r (true :: t) + x

def delayed (r ε k : ℚ) (n : ℕ) : Prop :=
  ∀ x : ℚ, -ε ≤ x → x ≤ ε → x < k ∧ k ≤ r ^ n + x

theorem history_bounded {r : ℚ} (lo : 0 ≤ r) (hi : r ≤ 1) (t : List Bool) :
    0 ≤ history r t ∧ (1 - r) * history r t ≤ 1 := by
  induction t with
  | nil => simp [history]
  | cons b t ih =>
    have h := mul_le_mul_of_nonneg_left ih.2 lo
    have hp := mul_nonneg lo ih.1
    cases b <;> simp only [history, Bool.false_eq_true, ite_false, ite_true] <;>
      constructor <;> linarith

theorem silence (r : ℚ) (n : ℕ) (t : List Bool) :
    history r (List.replicate n false ++ t) = r ^ n * history r t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, history, ih, pow_succ]
    simp
    ring

theorem isolated (r : ℚ) (n : ℕ) :
    history r (List.replicate n false ++ [true]) = r ^ n := by
  simp [silence, history]

theorem delayed_iff {r ε k : ℚ} (n : ℕ) (he : 0 ≤ ε) :
    delayed r ε k n ↔ ε < k ∧ k ≤ r ^ n - ε := by
  constructor
  · intro h
    exact ⟨(h ε (by linarith) le_rfl).1, by
      linarith [(h (-ε) le_rfl (by linarith)).2]⟩
  · rintro ⟨hl,hh⟩ x l u
    constructor <;> linarith

theorem delayed_possible {r ε : ℚ} (n : ℕ) (he : 0 ≤ ε) :
    (∃ k, delayed r ε k n) ↔ 2 * ε < r ^ n := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨l,u⟩ := (delayed_iff n he).mp hk
    linarith
  · intro h
    exact ⟨r ^ n / 2, (delayed_iff n he).mpr (by constructor <;> linarith)⟩

theorem overlap {r ε : ℚ} (n : ℕ) (lo : 0 ≤ r) (h : r ^ n ≤ 2 * ε) :
    ¬ ∃ classify : ℚ → Bool, ∀ x : ℚ, -ε ≤ x → x ≤ ε →
        classify x = false ∧ classify (r ^ n + x) = true := by
  rintro ⟨f, hf⟩
  have p := pow_nonneg lo n
  have a := (hf (r ^ n / 2) (by linarith) (by linarith)).1
  have b := (hf (-(r ^ n / 2)) (by linarith) (by linarith)).2
  rw [show r ^ n + -(r ^ n / 2) = r ^ n / 2 by ring, a] at b
  contradiction

theorem rapid : recent (1/4) (1/32) (2/3) := by
  intro t x l u
  obtain ⟨p,h⟩ := history_bounded (r := 1/4) (by norm_num) (by norm_num) t
  simp only [history, Bool.false_eq_true, ite_false, ite_true]
  constructor <;> linarith

theorem persistent {r : ℚ} (h : 15/16 ≤ r) : delayed r (1/32) (1/2) 8 := by
  apply (delayed_iff 8 (by norm_num)).mpr
  have p : (15/16 : ℚ) ^ 8 ≤ r ^ 8 := pow_le_pow_left₀ (by norm_num) h 8
  constructor
  · norm_num
  · linarith

theorem recent_limit {r ε k : ℚ} (he : 0 ≤ ε) (h : recent r ε k) :
    r + r ^ 2 + 2 * ε < 1 := by
  have a := (h [true,true] ε (by linarith) le_rfl).1
  have b := (h [] (-ε) le_rfl (by linarith)).2
  simp [history] at a b
  linarith

theorem weak_old {r ε k : ℚ} (lo : 0 ≤ r) (he : 0 ≤ ε) (h : recent r ε k) :
    r ^ 8 ≤ 1/16 := by
  have cut : r ≤ 2/3 := by
    by_contra! hbig
    nlinarith [recent_limit he h]
  exact (pow_le_pow_left₀ lo cut 8).trans (by norm_num)

theorem one_insufficient {r : ℚ} (lo : 0 ≤ r) :
    ¬ ∃ a b, recent r (1/32) a ∧ delayed r (1/32) b 8 := by
  rintro ⟨a,b,ha,hb⟩
  have h := (delayed_possible (r := r) (ε := 1/32) 8 (by norm_num)).mp ⟨b,hb⟩
  linarith [weak_old lo (by norm_num) ha]

theorem two_sufficient {s : ℚ} (hs : 15/16 ≤ s) :
    recent (1/4) (1/32) (2/3) ∧ delayed s (1/32) (1/2) 8 :=
  ⟨rapid, persistent hs⟩

end Research.AnswerMemory
