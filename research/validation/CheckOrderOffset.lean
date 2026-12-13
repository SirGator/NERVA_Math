import Mathlib

/-!
H185 und H186. Die Kontakte einer lokalen Zelle haben ganzzahlige
Koeffizienten C und zentrierte Eingänge Y. Untersucht wird die Wahl der
Abklingrate. Die Tastenfolge, das Endbild und eine Bedeutung der
Aufgaben bleiben gesondert zu prüfen. Die Eingaben sind fest vorgegeben.
-/
namespace Research.OrderOffset
open Finset

variable {J : Type} [Fintype J]

def I (C Y : J → ℤ) := ∑ j, C j * Int.sign (Y j)

section Paar

/- K und W sind die zentrierten Eingänge für Kopieren und Warten.
Zwei Nullen fallen unter gleich und tragen null bei. Der Beitrag
der entgegengesetzten Vorzeichen ist aus Sicht von K orientiert. -/
variable (C K W : J → ℤ)

def gleich := ∑ j with Int.sign (K j) = Int.sign (W j), C j * Int.sign (K j)

def gegen := ∑ j with Int.sign (K j) ≠ 0 ∧ Int.sign (K j) = -Int.sign (W j),
  C j * Int.sign (K j)

def allein := ∑ j with Int.sign (K j) ≠ 0 ∧ Int.sign (W j) = 0, C j * Int.sign (K j)

theorem zerlegung :
    I C K = gleich C K W + gegen C K W + allein C K W ∧
    I C W = gleich C K W - gegen C K W + allein C W K := by
  simp only [I, gleich, gegen, allein, sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
  constructor <;> apply sum_congr rfl <;> intro j _ <;>
    rcases Int.sign_trichotomy (K j) with hk | hk | hk <;>
    rcases Int.sign_trichotomy (W j) with hw | hw | hw <;> simp [hk, hw]

/-- Gleiche Vorzeichen tragen nur zum gemeinsamen Niveau bei.
Ein Vorzeichenwechsel zählt in der Differenz doppelt. -/
theorem differenz :
    I C K - I C W = 2 * gegen C K W + allein C K W - allein C W K := by
  obtain ⟨hk, hw⟩ := zerlegung C K W
  rw [hk, hw]
  ring

def trennt (k w b : ℤ) := 0 ≤ k + b ∧ w + b < 0

/-- Am linken Rand wird die Kopierrate gerade langsam. Am rechten
Rand würde auch Warten langsam und scheidet damit aus. -/
theorem intervall (k w b : ℤ) : trennt k w b ↔ -k ≤ b ∧ b < -w := by
  unfold trennt
  omega

theorem offset (k w : ℤ) : (∃ b, trennt k w b) ↔ w < k := by
  simp only [intervall]
  exact ⟨fun ⟨_, h, h'⟩ => neg_lt_neg_iff.mp (h.trans_lt h'),
    fun h => ⟨-k, le_rfl, neg_lt_neg h⟩⟩

theorem kriterium :
    (∃ b, trennt (I C K) (I C W) b) ↔
      0 < 2 * gegen C K W + allein C K W - allein C W K := by
  rw [offset, ← differenz, sub_pos]

end Paar

section Kanaele

/- Dieselbe nichtnegative reelle Gewichtung für beide Abfragen.
Die Eingangswerte sind die bereits summierten 16 Kanalströme. -/
abbrev Kanaele := Fin 16 → ℤ
abbrev Gewichte := Fin 16 → ℝ

noncomputable def gewichtet (g : Gewichte) (x : Kanaele) := ∑ i, g i * (x i : ℝ)

theorem sperre (k w : Kanaele) (h : ∀ i, k i - w i ≤ 0)
    (g : Gewichte) (hg : ∀ i, 0 ≤ g i) (b : ℝ) :
    ¬ (0 ≤ gewichtet g k + b ∧ gewichtet g w + b < 0) := by
  have le : gewichtet g k ≤ gewichtet g w := by
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr (sub_nonpos.mp (h i))) (hg i)
  rintro ⟨hk, hw⟩
  exact hw.not_ge (hk.trans (add_le_add_left le b))

/-- Für ein einzelnes Paar genügt ein einziger günstiger Kanal,
wenn alle anderen Gewichte null sein dürfen. Ein gemeinsamer Erfolg
bei weiteren Paaren folgt daraus nicht. -/
theorem kanal_iff (k w : Kanaele) :
    (∃ g : Gewichte, (∀ i, 0 ≤ g i) ∧ ∃ b : ℝ,
      0 ≤ gewichtet g k + b ∧ gewichtet g w + b < 0) ↔ ∃ i, 0 < k i - w i := by
  constructor
  · rintro ⟨g, hg, b, hb⟩
    by_contra fehlt
    exact sperre k w (fun i => le_of_not_gt fun h => fehlt ⟨i, h⟩) g hg b hb
  · rintro ⟨i, hi⟩
    refine ⟨fun j => if j = i then 1 else 0, fun j => by by_cases h : j = i <;> simp [h],
      -(k i : ℝ), ?_⟩
    have lt : (w i : ℝ) < k i := Int.cast_lt.mpr (sub_pos.mp hi)
    simp [gewichtet, ← sub_eq_add_neg, lt]

end Kanaele

section Bildlage

/- H186. Hier bezeichnen N und W die beiden Bildlagen. Die Kurse
haben dieselbe Länge n. C ist der gelernte Koeffizient, S die Summe
der Trainingsbilder und q das Testbild am jeweiligen Kontakt. -/
variable (n : ℕ) (CN CW SN SW qN qW : J → ℤ)

def Y (S q : J → ℤ) (j : J) := (n : ℤ) * q j - S j

/-- Vorzeichenkontrast zwischen den beiden Testbildern bei festem Kurs. -/
def d (S : J → ℤ) (j : J) := Int.sign (Y n S qN j) - Int.sign (Y n S qW j)

def kontrast (C S : J → ℤ) := I C (Y n S qN) - I C (Y n S qW)

theorem testlage (C S : J → ℤ) :
    kontrast n qN qW C S = ∑ j, C j * d n qN qW S j := by
  simp only [kontrast, I, d, mul_sub, sum_sub_distrib]

/-- Differenz der Testkontraste nach Unterricht in Bildlage N und W. -/
def interaktion := kontrast n qN qW CN SN - kontrast n qN qW CW SW

/-- Doppelte Beiträge der beiden Faktoren. Jede Änderung wird mit
der Summe der beiden Ausprägungen des jeweils anderen Faktors gewichtet.
So bleibt die Rechnung ganzzahlig und bevorzugt keinen der beiden Kurse. -/
def koeffizient := ∑ j, (CN j - CW j) * (d n qN qW SN j + d n qN qW SW j)

def zentrierung := ∑ j, (CN j + CW j) * (d n qN qW SN j - d n qN qW SW j)

theorem symmetrisch :
    2 * interaktion n CN CW SN SW qN qW =
      koeffizient n CN CW SN SW qN qW + zentrierung n CN CW SN SW qN qW := by
  simp only [interaktion, testlage, koeffizient, zentrierung, ← sum_sub_distrib,
    ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

/-- Bei unverändertem Vorzeichenkontrast entfällt der Beitrag der
Zentrierung, auch wenn sich die Bildsummen selbst unterscheiden. -/
theorem nur_koeffizient (h : ∀ j, d n qN qW SN j = d n qN qW SW j) :
    zentrierung n CN CW SN SW qN qW = 0 ∧
      interaktion n CN CW SN SW qN qW = ∑ j, (CN j - CW j) * d n qN qW SN j := by
  simp only [zentrierung, interaktion, testlage, h, sub_self, mul_zero, sum_const_zero,
    sub_mul, sum_sub_distrib, and_self]

/-- Auch bei identischen Koeffizienten kann die Zentrierung den
Vorzeichenkontrast und damit den Stromunterschied beeinflussen. -/
theorem nur_zentrierung (C : J → ℤ) :
    koeffizient n C C SN SW qN qW = 0 ∧
      interaktion n C C SN SW qN qW = ∑ j, C j * (d n qN qW SN j - d n qN qW SW j) := by
  simp only [koeffizient, interaktion, testlage, sub_self, zero_mul, sum_const_zero,
    mul_sub, sum_sub_distrib, and_self]

end Bildlage

end Research.OrderOffset
