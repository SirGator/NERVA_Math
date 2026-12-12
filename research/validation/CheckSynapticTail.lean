import Mathlib

/-!
H144. Eine bestehende Verbindung, ein Takt von 10 ms. Der eigene
Rückmeldeimpuls kann den alten Beitrag vor der Übertragung löschen.
Ein frischer lokaler Impuls lädt erst für den Folgetakt. Die
Lerngewichte sind fest. Die Wahl der Motoren und das Verhalten des
Netzes liegen außerhalb dieser Rechnung.
-/
namespace Research.SynapticTail
open Finset

def Q : ℕ := 65536

def zerfall (k e : ℕ) := k * e / 64

def paket (hemmung kopie : Bool) (e : ℕ) : ℕ :=
  if hemmung && kopie then 0 else e

def strom (e : ℕ) : ℚ := (13/20) * (e : ℚ) / Q

def schritt (k : ℕ) (hemmung kopie impuls : Bool) (e : ℕ) :=
  if impuls then Q else zerfall k (paket hemmung kopie e)

theorem streng (k e : ℕ) (hk : k < 64) (he : 0 < e) : zerfall k e < e := by
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mpr
  rw [mul_comm e]
  exact Nat.mul_lt_mul_of_pos_right hk he

theorem sinkt (k e : ℕ) (hk : k < 64) : zerfall k e ≤ e := by
  by_cases h : 0 < e
  · exact (streng k e hk h).le
  · simp [zerfall, show e = 0 by omega]

theorem begrenzt (k e : ℕ) (hk : k < 64) (he : e ≤ Q) (h c b : Bool) :
    paket h c e ≤ Q ∧ schritt k h c b e ≤ Q ∧
    0 ≤ strom (paket h c e) ∧ strom (paket h c e) ≤ 13/20 := by
  have hp : paket h c e ≤ Q := by
    unfold paket
    split <;> omega
  have hs : schritt k h c b e ≤ Q := by
    unfold schritt
    split
    · exact le_rfl
    · exact (sinkt _ _ hk).trans hp
  have cap : (paket h c e : ℚ) ≤ Q := by exact_mod_cast hp
  refine ⟨hp, hs, ?_⟩
  unfold strom
  change (paket h c e : ℚ) ≤ (65536 : ℕ) at cap
  push_cast at cap
  norm_num [Q]
  constructor
  · positivity
  · linarith

/-- Bei aktiver Hemmung verschwindet jeder Unterschied der alten
Ladungen sofort. Ein zeitgleicher lokaler Impuls darf neu laden. -/
theorem unterbrechen (k e f : ℕ) (b : Bool) :
    strom (paket true true e) = 0 ∧
    schritt k true true b e = schritt k true true b f ∧
    schritt k true true b e = (if b then Q else 0) ∧
    paket false true e = e := by
  simp [strom, paket, schritt, zerfall]

def folge (k : ℕ) (h : Bool) (e : ℕ) (kopie impuls : ℕ → Bool) : ℕ → ℕ
  | 0 => e
  | t+1 => schritt k h (kopie t) (impuls t) (folge k h e kopie impuls t)

/-- Nur bei identischen künftigen Kopien und lokalen Impulsen. -/
theorem vergleich (k e : ℕ) (c b : ℕ → Bool) (t : ℕ) :
    folge k true e c b t ≤ folge k false e c b t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [folge, folge, schritt, schritt]
    split
    · exact le_rfl
    · apply Nat.div_le_div_right
      apply Nat.mul_le_mul_left
      cases h : c t <;> simp [paket, ih]

def rest (k e : ℕ) : ℕ → ℕ
  | 0 => e
  | t+1 => zerfall k (rest k e t)

theorem ohne_reiz (k e : ℕ) (h : Bool) (t : ℕ) :
    folge k h e (fun _ => false) (fun _ => false) t = rest k e t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [folge, schritt, paket, rest, ih]

/-- Wegen der Abrundung geht pro Takt mindestens eine ganze Einheit
verloren, solange noch etwas übrig ist. -/
theorem ende (k e : ℕ) (hk : k < 64) (t : ℕ) : rest k e t ≤ e - t := by
  induction t with
  | zero => simp [rest]
  | succ t ih =>
    rw [rest]
    by_cases h : 0 < rest k e t
    · have := streng k _ hk h
      omega
    · simp [zerfall, show rest k e t = 0 by omega]

private theorem ohne_hemmung (k e : ℕ) (c : ℕ → Bool) (t : ℕ) :
    folge k false e c (fun _ => false) t = rest k e t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [folge, schritt, paket, rest, ih]

theorem still (k e : ℕ) (hk : k < 64) (h : Bool) (c : ℕ → Bool)
    (t : ℕ) (genug : e ≤ t) : folge k h e c (fun _ => false) t = 0 := by
  have ungebremst := ohne_hemmung k e c t
  have leer := ende k e hk t
  cases h
  · omega
  · have := vergleich k e c (fun _ => false) t
    omega

def ladung (k e n : ℕ) := ∑ t ∈ range n, rest k e t

/-- Diskrete Ladungsbilanz für jeden Horizont n. Bewertet werden die
übertragenen Beiträge vor dem Zerfall und der am Ende vorhandene Rest. -/
theorem bilanz (k e : ℕ) (hk : k < 64) (n : ℕ) :
    (64-k) * ladung k e n + 64 * rest k e n ≤ 64 * e := by
  induction n with
  | zero => simp [ladung, rest]
  | succ n ih =>
    have geteilt : 64 * zerfall k (rest k e n) ≤ k * rest k e n := by
      exact Nat.mul_div_le _ _
    have ganz : (64-k) * rest k e n + k * rest k e n = 64 * rest k e n := by
      rw [← add_mul, Nat.sub_add_cancel hk.le]
    rw [ladung, sum_range_succ, mul_add, rest]
    unfold ladung at ih
    omega

/-- Eine Einheit im normierten Integral entspricht einem Paket der
Stärke 0,65 für einen Takt. Langsam mit Achtelamplitude bleibt das
Gesamtbudget ebenfalls unter oder gleich acht solchen Paketen. -/
theorem budget (n : ℕ) :
    ladung 56 Q n ≤ 8*Q ∧ ladung 63 Q n ≤ 64*Q ∧
    strom (ladung 63 Q n) / 8 ≤ 8 * strom Q := by
  have a := bilanz 56 Q (by decide) n
  have b := bilanz 63 Q (by decide) n
  have kurz : ladung 56 Q n ≤ 8 * Q := by omega
  have lang : ladung 63 Q n ≤ 64 * Q := by omega
  refine ⟨kurz, lang, ?_⟩
  have cap : (ladung 63 Q n : ℚ) ≤ 64 * Q := by exact_mod_cast lang
  unfold Q at cap
  push_cast at cap
  norm_num [strom, Q]
  linarith

set_option maxRecDepth 4096 in
/-- Bei Impuls in Takt 0 liegt das erste volle Paket in Takt 1.
Die Werte nach 31, 63 und 95 Zerfällen sind also für Takt 32, 64
und 96 bestimmt. -/
theorem werte :
    rest 56 Q 31 = 1041 ∧ rest 56 Q 63 = 11 ∧ rest 56 Q 95 = 0 ∧
    rest 63 Q 31 = 40209 ∧ rest 63 Q 63 = 24279 ∧ rest 63 Q 95 = 14656 ∧
    rest 56 Q 71 = 1 ∧ rest 56 Q 72 = 0 ∧
    rest 63 Q 476 = 1 ∧ rest 63 Q 477 = 0 := by
  decide +kernel

/-- Bei gleicher Ladung zum Start und ohne weitere lokale Impulse
kann eine beliebige Folge von Kopien die Summe nur verringern. -/
theorem mit_kopien (k e n : ℕ) (c : ℕ → Bool) :
    (∑ t ∈ range n, paket true (c t) (folge k true e c (fun _ => false) t)) ≤
      ladung k e n := by
  apply sum_le_sum
  intro t _
  have gleich := ohne_hemmung k e c t
  have klein := vergleich k e c (fun _ => false) t
  rw [gleich] at klein
  unfold paket
  split
  · exact Nat.zero_le _
  · exact klein

/-- Exakte Ganzzahlsumme nach einer einzigen Aufladung. -/
private def rechnen (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, total => total
  | n+1, e, total => rechnen k n (zerfall k e) (total+e)

private theorem mehr (k n e : ℕ) : rest k e (n+1) = rest k (zerfall k e) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rest, ih, ← rest]

private theorem korrekt (k n e total : ℕ) :
    rechnen k n e total = total + ladung k e n := by
  induction n generalizing e total with
  | zero => simp [rechnen, ladung]
  | succ n ih =>
    rw [rechnen, ih, ladung, ladung, sum_range_succ']
    simp only [mehr, show rest k e 0 = e by rfl]
    omega

set_option maxRecDepth 8192 in
theorem summen : ladung 56 Q 72 = 524059 ∧ ladung 63 Q 477 = 4179289 := by
  have a : rechnen 56 72 Q 0 = 524059 := by decide +kernel
  have b : rechnen 63 477 Q 0 = 4179289 := by decide +kernel
  rw [korrekt, zero_add] at a b
  exact ⟨a,b⟩

end Research.SynapticTail
