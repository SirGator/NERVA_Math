import Mathlib

/-!
H176. Ganzzahlige Rechnung pro Kontakt und Zelle. Die Multiplikationen
und Additionen setzen bereits auf Int64 erweiterte Operanden voraus.
Ein Zustand darf bei 288 Bildern noch gelesen werden. Lernen erfordert
vor dem Schritt strikt weniger als 288 Bilder.
-/
namespace Research.PanelLimit

structure Zustand where
  n : ℤ
  sx : ℤ
  sz : ℤ
  sxz : ℤ

def passt (v : ℤ) := Int64.minValue.toInt ≤ v ∧ v ≤ Int64.maxValue.toInt
def bereich (x m : ℤ) := 0 ≤ x ∧ x ≤ m

/-- Die Schranken der gespeicherten Zähler schließen auch die
gemeinsame Untergrenze der Produktsumme ein. -/
def gueltig (s : Zustand) :=
  bereich s.n 288 ∧ bereich s.sx (255 * s.n) ∧ bereich s.sz (1024 * s.n) ∧
  max 0 (1024 * s.sx + 255 * s.sz - 255 * 1024 * s.n) ≤ s.sxz ∧
  s.sxz ≤ min (1024 * s.sx) (255 * s.sz)

def schritt (s : Zustand) (x z : ℤ) : Zustand :=
  ⟨s.n + 1, s.sx + x, s.sz + z, s.sxz + x*z⟩

def C (s : Zustand) := s.n * s.sxz - s.sx * s.sz
def Y (s : Zustand) (x : ℤ) := s.n * x - s.sx

def K : ℤ := 288^2 * 255 * 1024
def L : ℤ := 288^3 * 255^2 * 1024

theorem eckwerte :
    4096 * L = 6515049635197747200 ∧ 4096 * K = 88712549498880 ∧
    4096 * L < 2^63 ∧ Int64.minValue.toInt ≤ -(4096 * L) ∧
    4096 * L ≤ Int64.maxValue.toInt := by decide +kernel

private theorem sicher {v : ℤ} (h : |v| ≤ 4096 * L) : passt v :=
  ⟨eckwerte.2.2.2.1.trans (abs_le.mp h).1, (abs_le.mp h).2.trans eckwerte.2.2.2.2⟩

private theorem produkt {x y m n : ℤ} (a : bereich x m) (b : bereich y n) :
    bereich (x*y) (m*n) :=
  ⟨mul_nonneg a.1 b.1, mul_le_mul a.2 b.2 b.1 (a.1.trans a.2)⟩

theorem leer : gueltig ⟨0,0,0,0⟩ := by
  unfold gueltig bereich
  decide

/-- Auch bei der Kontrolle des Speicherstands sind die Zwischenwerte
vor dem Vergleich mit sxz im zulässigen Bereich. -/
theorem kontrolle (s : Zustand) (hn : bereich s.n 288)
    (hx : bereich s.sx (255 * s.n)) (hz : bereich s.sz (1024 * s.n)) :
    ∀ v ∈ [255*s.n, 1024*s.n, 1024*s.sx, 255*s.sz, 255*1024, 255*1024*s.n,
      1024*s.sx + 255*s.sz, 1024*s.sx + 255*s.sz - 255*1024*s.n], passt v := by
  intro v hv
  apply sicher
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  unfold bereich at hn hx hz
  rw [abs_le, L]
  omega

theorem aktualisierung (s : Zustand) (ok : gueltig s) (frei : s.n < 288)
    (x z : ℤ) (hx : bereich x 255) (hz : bereich z 1024) :
    gueltig (schritt s x z) ∧
    ∀ v ∈ [x*z, s.sxz + x*z, s.sx + x, s.sz + z, s.n + 1], passt v := by
  have hp := produkt hx hz
  have u := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hz.2)
  have a := mul_le_mul_of_nonneg_left hz.2 hx.1
  have b := mul_le_mul_of_nonneg_right hx.2 hz.1
  ring_nf at u a
  simp only [gueltig, bereich, schritt, max_le_iff, le_min_iff] at ok hx hz hp ⊢
  constructor
  · omega
  · intro v hv
    apply sicher
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rw [abs_le, L]
    omega

private theorem vorzeichen (y : ℤ) : |Int.sign y| ≤ 1 := by
  rcases lt_trichotomy y 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h, abs_neg, abs_one]
  · subst y
    decide
  · rw [Int.sign_eq_one_of_pos h, abs_one]

/-- Die Subtraktion zweier nichtnegativer Größen mit derselben
Obergrenze benötigt keinen zusätzlichen Faktor zwei. -/
theorem grenzen (s : Zustand) (ok : gueltig s) (x : ℤ) (hx : bereich x 255) :
    bereich (s.n*s.sxz) K ∧ bereich (s.sx*s.sz) K ∧ |C s| ≤ K ∧
    bereich (s.n*x) (288*255) ∧ |Y s x| ≤ 288*255 ∧
    |C s * Y s x| ≤ L ∧ |C s * Int.sign (Y s x)| ≤ K := by
  have hn := ok.1
  simp only [gueltig, bereich, max_le_iff, le_min_iff] at ok
  have a := produkt hn (show bereich s.sxz (288*255*1024) by unfold bereich; omega)
  have b := produkt (show bereich s.sx (288*255) by unfold bereich; omega)
    (show bereich s.sz (288*1024) by unfold bereich; omega)
  change bereich (s.n*s.sxz) K at a
  change bereich (s.sx*s.sz) K at b
  have c : |C s| ≤ K := by
    rw [C, abs_le]
    unfold bereich at a b
    omega
  have d := produkt hn hx
  have e : |Y s x| ≤ 288*255 := by
    rw [Y, abs_le]
    unfold bereich at d
    omega
  refine ⟨a,b,c,d,e,?_,?_⟩
  · rw [abs_mul]
    change _ ≤ K * (288*255)
    exact mul_le_mul c e (abs_nonneg _) (by decide)
  · rw [abs_mul]
    rw [← mul_one K]
    exact mul_le_mul c (vorzeichen _) (abs_nonneg _) (by decide)

theorem zwischenwerte (s : Zustand) (ok : gueltig s) (x : ℤ) (hx : bereich x 255) :
    ∀ v ∈ [s.n, s.sx, s.sz, s.sxz, s.n*s.sxz, s.sx*s.sz, C s, s.n*x, Y s x,
      Int.sign (Y s x), C s * Y s x, C s * Int.sign (Y s x)], passt v := by
  have g := grenzen s ok x hx
  have h := vorzeichen (Y s x)
  intro v hv
  apply sicher
  simp only [gueltig, bereich, max_le_iff, le_min_iff, abs_le, K, L,
    List.mem_cons, List.not_mem_nil, or_false] at ok g h hv ⊢
  omega

abbrev Kanal := Fin 4096

private theorem betrag (f : Kanal → ℤ) (T : Finset Kanal) (m : ℤ)
    (hm : 0 ≤ m) (h : ∀ j, |f j| ≤ m) :
    |∑ j ∈ T, f j| ≤ 4096 * m := by
  have card : (T.card : ℤ) ≤ 4096 := by
    exact_mod_cast (show T.card ≤ 4096 by simpa [Kanal] using Finset.card_le_univ T)
  calc
    _ ≤ ∑ j ∈ T, |f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ T, m := Finset.sum_le_sum fun j _ => h j
    _ = (T.card : ℤ) * m := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right card hm

/-- T ist jede Teilmenge der 4096 Kontakte, einschließlich jeder
Zwischensumme bei beliebiger Reihenfolge ohne Mehrfachzählung. -/
theorem teilsummen (s : Kanal → Zustand) (x : Kanal → ℤ)
    (ok : ∀ j, gueltig (s j)) (hx : ∀ j, bereich (x j) 255) (T : Finset Kanal) :
    let l := ∑ j ∈ T, C (s j) * Y (s j) (x j)
    let v := ∑ j ∈ T, C (s j) * Int.sign (Y (s j) (x j))
    |l| ≤ 4096 * L ∧ |v| ≤ 4096 * K ∧ passt l ∧ passt v := by
  have h (j) := (grenzen (s j) (ok j) (x j) (hx j)).2.2.2.2.2
  have a := betrag (fun j => C (s j) * Y (s j) (x j)) T L (by decide) (fun j => (h j).1)
  have b := betrag (fun j => C (s j) * Int.sign (Y (s j) (x j))) T K (by decide) (fun j => (h j).2)
  exact ⟨a, b, sicher a, sicher (b.trans (by decide))⟩

end Research.PanelLimit
