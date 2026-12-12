import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
H136. Die Hemmung wirkt auf eine einzelne Assoziationszelle beim Impuls
der entsprechenden Rückmeldezelle. Die Rechnung umfasst den lokalen
Antrieb und eine ideale LIF-Zelle mit einem Eingangspaket je 320 ms,
Ruhe und Rücksetzung bei null, Schwelle eins und ohne weiteren Strom.
Sie setzt exakte Arithmetik voraus. Die spätere Motorwahl bleibt offen.
-/
namespace Research.LocalInhibition
open Finset
open scoped symmDiff

variable {I K : Type} [DecidableEq I]

/-- X ist die Menge aktiver Kanäle, C die Menge leitender Kontakte. -/
def antrieb (C X : Finset I) (kopie : Bool) : ℤ :=
  32 * ((C ∩ X).card : ℤ) - 16 * (C.card : ℤ) - 15 * (X.card : ℤ)
    - (if kopie then 128 else 0)

theorem abstand (C X : Finset I) (b : Bool) :
    antrieb C X b = (X.card : ℤ) - 16 * ((C ∆ X).card : ℤ)
      - (if b then 128 else 0) := by
  have disj : Disjoint (C \ X) (X \ C) := by
    exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  have a := card_inter_add_card_sdiff C X
  have z := card_inter_add_card_sdiff X C
  rw [inter_comm X C] at z
  rw [antrieb, Finset.symmDiff_def, card_union_of_disjoint disj]
  omega

theorem grenze (C X : Finset I) :
    8 ≤ antrieb C X true ↔ 136 + 16 * (C ∆ X).card ≤ X.card := by
  rw [abstand]
  simp only [↓reduceIte]
  omega

theorem still (C X : Finset I) (wenig : X.card < 136) : antrieb C X true < 8 := by
  rw [← not_le, grenze]
  omega

/-- Exakt 136 passende Kanäle genügen trotz Rückmeldung. -/
theorem keine_sperre :
    ∃ C : Finset (Fin 1024), C.card = 136 ∧ antrieb C C true = 8 := by
  obtain ⟨C, _, h⟩ := exists_subset_card_eq
    (show 136 ≤ (univ : Finset (Fin 1024)).card by simp)
  exact ⟨C, h, by simp [antrieb, h]⟩

theorem nur_eigener_port [DecidableEq K] (C : K → Finset I) (X : Finset I)
    (k j : K) (verschieden : j ≠ k) :
    antrieb (C j) X (decide (j = k)) = antrieb (C j) X false ∧
    antrieb (C k) X (decide (k = k)) = antrieb (C k) X false - 128 := by
  simp [verschieden, antrieb]

theorem bereich (C X : Finset (Fin 1024)) (b : Bool) :
    -16512 ≤ antrieb C X b ∧ antrieb C X b ≤ 1024 := by
  have hx : X.card ≤ 1024 := by simpa using card_le_univ X
  have hd : (C ∆ X).card ≤ 1024 := by simpa using card_le_univ (C ∆ X)
  rw [abstand]
  split <;> omega

noncomputable section

/-- Restladung vor dem Paket plus der um eine halbe Stufe zentrierte Eingang. -/
def spannung (v : ℝ) (d : ℤ) : ℝ := v + ((d : ℝ) + 1/2)/8

/-- Scharfe Grenze. Zu negative Reste verhindern einen Treffer bei 8,
zu positive erzeugen schon bei 7 einen Treffer. -/
theorem scharf (v : ℝ) :
    (∀ d : ℤ, -16512 ≤ d → d ≤ 1024 → (1 ≤ spannung v d ↔ 8 ≤ d)) ↔
      -1/16 ≤ v ∧ v < 1/16 := by
  constructor
  · intro h
    have a := (h 8 (by decide) (by decide)).mpr (by decide)
    have b := lt_of_not_ge (mt (h 7 (by decide) (by decide)).mp (by decide))
    norm_num [spannung] at a b
    constructor <;> linarith
  · rintro ⟨lo, hi⟩ d _ _
    unfold spannung
    constructor
    · intro h
      by_contra hn
      have small : (d : ℝ) ≤ 7 := by exact_mod_cast (show d ≤ 7 by omega)
      linarith
    · intro h
      have enough : (8 : ℝ) ≤ d := by exact_mod_cast h
      linarith

theorem daempfung :
    0 ≤ Real.exp (-(320 : ℝ)/20) ∧ Real.exp (-(320 : ℝ)/20) ≤ 1/1000000 := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  have lower : (5/2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have power := pow_lt_pow_left₀ lower (by norm_num) (by decide : (16 : ℕ) ≠ 0)
  rw [show -(320 : ℝ)/20 = -((16 : ℕ) * (1 : ℝ)) by norm_num,
      Real.exp_neg, Real.exp_nat_mul, inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

def weiter (r v : ℝ) (d : ℤ) : ℝ :=
  if 1 ≤ spannung v d then 0 else r * spannung v d

/-- Auch beliebig viele aufeinanderfolgende negative Pakete sind abgedeckt. -/
theorem invariant (r v : ℝ) (d : ℤ) (hr : 0 ≤ r ∧ r ≤ 1/1000000)
    (hv : -1/16 ≤ v ∧ v < 1/16) (hd : -16512 ≤ d) :
    -1/16 ≤ weiter r v d ∧ weiter r v d < 1/16 := by
  unfold weiter
  split
  · norm_num
  · rename_i h
    have bound : (-16512 : ℝ) ≤ d := by exact_mod_cast hd
    have low : -2064 ≤ spannung v d := by
      unfold spannung
      linarith [hv.1]
    have a := mul_le_mul_of_nonneg_left low hr.1
    have b := mul_le_mul_of_nonneg_left (le_of_not_ge h) hr.1
    constructor <;> linarith [hr.2]

theorem folge (v : ℕ → ℝ) (d : ℕ → ℤ)
    (start : -1/16 ≤ v 0 ∧ v 0 < 1/16)
    (regel : ∀ n, v (n+1) = weiter (Real.exp (-(320 : ℝ)/20)) (v n) (d n))
    (voll : ∀ n, -16512 ≤ d n ∧ d n ≤ 1024) (n : ℕ) :
    1 ≤ spannung (v n) (d n) ↔ 8 ≤ d n := by
  have klein : -1/16 ≤ v n ∧ v n < 1/16 := by
    induction n with
    | zero => exact start
    | succ k ih =>
      rw [regel]
      exact invariant _ _ _ daempfung ih (voll k).1
  exact (scharf _).mpr klein _ (voll n).1 (voll n).2

/-- Der Abstandstest entscheidet für jedes Paket mit eigener Rückmeldung.
Die frühere Reiz- und Rückmeldefolge darf beliebig wechseln. -/
theorem lokale_antwort (C X : ℕ → Finset (Fin 1024)) (b : ℕ → Bool) (v : ℕ → ℝ)
    (start : -1/16 ≤ v 0 ∧ v 0 < 1/16)
    (regel : ∀ n, v (n+1) = weiter (Real.exp (-(320 : ℝ)/20)) (v n)
      (antrieb (C n) (X n) (b n))) (n : ℕ) (kopie : b n = true) :
    1 ≤ spannung (v n) (antrieb (C n) (X n) (b n)) ↔
      136 + 16 * (C n ∆ X n).card ≤ (X n).card := by
  have h := folge v (fun k => antrieb (C k) (X k) (b k)) start regel
    (fun k => bereich _ _ _) n
  exact h.trans (by rw [kopie, grenze])

end
end Research.LocalInhibition
