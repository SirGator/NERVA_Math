import Mathlib

/-!
H148. Für einen Kontakt ist x die örtliche Helligkeit und z die
gleichzeitige erregende Eingangssumme der betreffenden Zelle.
Die Regel erhält weder Auftragsnamen noch Zielwerte. Die Einteilung
in zwei Kontexte dient nur der nachträglichen Rechnung. Alle Zahlen
sind exakte ganze Zahlen ohne Überlauf. Der Strom ist unnormiert.
-/
namespace Research.DendriticCovariance

abbrev Messung := ℤ × ℤ

structure Speicher where
  t : ℕ
  sx : ℤ
  sz : ℤ
  sxz : ℤ

def schritt (s : Speicher) (p : Messung) : Speicher :=
  ⟨s.t+1, s.sx+p.1, s.sz+p.2, s.sxz+p.1*p.2⟩

def lernen (xs : List Messung) := xs.foldl schritt ⟨0,0,0,0⟩

def kov (s : Speicher) := (s.t : ℤ)*s.sxz - s.sx*s.sz
def beitrag (s : Speicher) (x : ℤ) := kov s * ((s.t : ℤ)*x - s.sx)

/-- Vier lokale Zähler genügen bei Fortsetzung aus jedem Zwischenstand. -/
theorem online (xs : List Messung) (s : Speicher) :
    xs.foldl schritt s = ⟨s.t + xs.length,
      s.sx + (xs.map Prod.fst).sum, s.sz + (xs.map Prod.snd).sum,
      s.sxz + (xs.map fun p => p.1*p.2).sum⟩ := by
  induction xs generalizing s with
  | nil => simp
  | cons p xs ih =>
    rw [List.foldl_cons, ih]
    simp [schritt, add_assoc, Nat.add_comm 1]

theorem reihenfolge {xs ys : List Messung} (h : xs.Perm ys) : lernen xs = lernen ys := by
  rw [lernen, lernen, online, online, h.length_eq, (h.map Prod.fst).sum_eq,
      (h.map Prod.snd).sum_eq, (h.map fun p => p.1*p.2).sum_eq]

def block (x : ℤ) (z : List ℤ) : List Messung := z.map fun a => (x,a)

theorem blocksumme (x : ℤ) (z : List ℤ) :
    ((block x z).map Prod.fst).sum = (z.length : ℤ)*x ∧
    ((block x z).map Prod.snd).sum = z.sum ∧
    ((block x z).map fun p => p.1*p.2).sum = x*z.sum := by
  induction z with
  | nil => simp [block]
  | cons a z ih =>
    rw [show block x (a::z) = (x,a)::block x z by rfl]
    obtain ⟨hx,hz,hxz⟩ := ih
    simp [hx,hz,hxz, mul_add, add_mul, add_comm]

/-- Eine im gesamten Lernverlauf konstante Helligkeit trägt sogar
für eine später geänderte Helligkeit nichts bei. -/
theorem unveraendert (x neu : ℤ) (z : List ℤ) :
    kov (lernen (block x z)) = 0 ∧ beitrag (lernen (block x z)) neu = 0 := by
  obtain ⟨hx,hz,hxz⟩ := blocksumme x z
  have n : (block x z).length = z.length := by simp [block]
  have h : kov (lernen (block x z)) = 0 := by
    rw [lernen, online, kov]
    simp [hx,hz,hxz,n, mul_assoc]
  simp [beitrag,h]

def paar (x y : ℤ) (a b : List ℤ) := lernen (block x a ++ block y b)

/-- a und b dürfen beliebig schwanken. Ihre Summen sind die gesamten
erregenden Eingänge dieser Zelle in den beiden Kontexten. -/
theorem lokal (x y : ℤ) (a b : List ℤ) (n : ℕ) (ha : a.length = n) (hb : b.length = n) :
    kov (paar x y a b) = n*(x-y)*(a.sum-b.sum) ∧
    beitrag (paar x y a b) x = (n : ℤ)^2*(a.sum-b.sum)*(x-y)^2 ∧
    beitrag (paar x y a b) y = -((n : ℤ)^2*(a.sum-b.sum)*(x-y)^2) := by
  obtain ⟨ax,az,axz⟩ := blocksumme x a
  obtain ⟨bx,bz,bxz⟩ := blocksumme y b
  have l (u : ℤ) (z : List ℤ) : (block u z).length = z.length := by simp [block]
  unfold paar lernen
  rw [online]
  simp [beitrag,kov,List.map_append,List.sum_append,ax,az,axz,bx,bz,bxz,l,ha,hb]
  constructor
  · ring
  · constructor <;> ring

variable {J : Type} [Fintype J]

def abstand (A B : J → ℤ) := ∑ j, (A j-B j)^2
def strom (s : J → Speicher) (X : J → ℤ) := ∑ j, beitrag (s j) (X j)
def feld (A B : J → ℤ) (a b : List ℤ) := fun j => paar (A j) (B j) a b

/-- Der Strom in A ist n² mal der Differenz der Gesamtsummen mal dem
quadrierten Abstand beider Bilder. In B dreht sich das Vorzeichen um. -/
theorem kontexte (A B : J → ℤ) (a b : List ℤ) (n : ℕ) (ha : a.length = n) (hb : b.length = n) :
    strom (feld A B a b) A = (n : ℤ)^2*(a.sum-b.sum)*abstand A B ∧
    strom (feld A B a b) B = -strom (feld A B a b) A := by
  constructor
  · rw [strom, abstand, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (lokal (A j) (B j) a b n ha hb).2.1
  · rw [strom, strom, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨_,x,y⟩ := lokal (A j) (B j) a b n ha hb
    unfold feld
    rw [x,y]

/-- Spezialfall mit pro Messung konstanten Werten u und v. -/
theorem konstant (A B : J → ℤ) (u v : ℤ) (n : ℕ) :
    strom (feld A B (List.replicate n u) (List.replicate n v)) A =
      (n : ℤ)^3*(u-v)*abstand A B := by
  rw [(kontexte A B _ _ n (by simp) (by simp)).1]
  simp only [List.sum_replicate, nsmul_eq_mul]
  ring

theorem getrennt {A B : J → ℤ} (h : A ≠ B) : 0 < abstand A B := by
  obtain ⟨j,hj⟩ : ∃ j, A j ≠ B j := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨j, Finset.mem_univ _,
    sq_pos_of_ne_zero (sub_ne_zero.mpr hj)⟩

/-- Bei verschiedenen Bildern und wenigstens einer Messung pro Kontext
bestimmt allein die Differenz der Gesamtsummen das Vorzeichen. -/
theorem vorzeichen (A B : J → ℤ) (a b : List ℤ) (n : ℕ)
    (ha : a.length = n) (hb : b.length = n) (hn : 0 < n) (h : A ≠ B) :
    (0 < strom (feld A B a b) A ↔ b.sum < a.sum) ∧
    (strom (feld A B a b) A = 0 ↔ a.sum = b.sum) ∧
    (strom (feld A B a b) A < 0 ↔ a.sum < b.sum) := by
  have pos := getrennt h
  have num : 0 < (n : ℤ)^2 := by positivity
  rw [(kontexte A B a b n ha hb).1]
  constructor
  · rw [mul_pos_iff_of_pos_right pos, mul_pos_iff_of_pos_left num, sub_pos]
  constructor
  · simp [pos.ne', num.ne', sub_eq_zero]
  · have eq : ∀ x y : ℤ, 0 < x → (y * x < 0 ↔ y < 0) := by
      intro x y hx
      simpa only [zero_mul] using
        (mul_lt_mul_iff_left₀ hx : y*x < 0*x ↔ y < 0)
    rw [eq _ _ pos, mul_comm, eq _ _ num, sub_neg]

abbrev Raster := Fin 64 × Fin 64

/-- M begrenzt die Helligkeitsdifferenz je Kanal. Die Grenze kann
auch mit den direkt gemessenen Gesamtsummen ausgewertet werden. -/
theorem schranke (A B : Raster → ℤ) (a b : List ℤ) (n : ℕ)
    (ha : a.length = n) (hb : b.length = n) (M : ℤ) (cap : ∀ j, |A j-B j| ≤ M) :
    |strom (feld A B a b) A| ≤ (n : ℤ)^2 * |a.sum-b.sum| * (4096*M^2) := by
  have low : 0 ≤ abstand A B := Finset.sum_nonneg fun j _ => sq_nonneg _
  have high : abstand A B ≤ 4096*M^2 := by
    calc
      _ ≤ ∑ _j : Raster, M^2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (cap j) 2
      _ = _ := by norm_num [Raster]
  rw [(kontexte A B a b n ha hb).1, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg low]
  exact mul_le_mul_of_nonneg_left high (by positivity)

/-! Beliebige Eingaben. Hier zählt t alle Messungen zusammen.
Es wird keine Stationarität und keine gleich häufige Belegung vorausgesetzt. -/

def bereich (x M : ℤ) := 0 ≤ x ∧ x ≤ M
def erlaubt (M : ℤ) (p : Messung) := bereich p.1 M ∧ bereich p.2 1024

private theorem produkt {x y M N : ℤ} (a : bereich x M) (b : bereich y N) :
    bereich (x*y) (M*N) :=
  ⟨mul_nonneg a.1 b.1, mul_le_mul a.2 b.2 b.1 (a.1.trans a.2)⟩

private theorem summe (xs : List Messung) (f : Messung → ℤ) (M : ℤ)
    (h : ∀ p ∈ xs, bereich (f p) M) :
    bereich (xs.map f).sum (xs.length*M) := by
  induction xs with
  | nil => simp [bereich]
  | cons p ys ih =>
    have a := h p (by simp)
    have b := ih fun q hq => h q (by simp [hq])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact ⟨add_nonneg a.1 b.1, by rw [add_comm _ M]; exact add_le_add a.2 b.2⟩

/-- Jeder Messpräfix mit höchstens 256 Bildern erfüllt diese Grenzen.
Das Einzelprodukt xz entsteht bereits bei der lokalen Aktualisierung. -/
theorem zaehler (M : ℤ) (hM : 0 ≤ M) (xs : List Messung)
    (len : xs.length ≤ 256) (ok : ∀ p ∈ xs, erlaubt M p) :
    let s := lernen xs
    bereich s.t 256 ∧ bereich s.sx (256*M) ∧ bereich s.sz (256*1024) ∧
    bereich s.sxz (256*(M*1024)) ∧ ∀ p ∈ xs, bereich (p.1*p.2) (M*1024) := by
  have n : (xs.length : ℤ) ≤ 256 := by exact_mod_cast len
  have bound (f : Messung → ℤ) (C : ℤ) (hc : 0 ≤ C) (h : ∀ p ∈ xs, bereich (f p) C) :
      bereich (xs.map f).sum (256*C) := by
    obtain ⟨a,b⟩ := summe xs f C h
    exact ⟨a,b.trans (mul_le_mul_of_nonneg_right n hc)⟩
  have h (p) (hp : p ∈ xs) := produkt (ok p hp).1 (ok p hp).2
  simp only [lernen, online, zero_add]
  exact ⟨⟨by positivity, n⟩, bound _ _ hM (fun p hp => (ok p hp).1),
    bound _ _ (by norm_num) (fun p hp => (ok p hp).2), bound _ _ (by positivity) h, h⟩

def kovGrenze (M : ℤ) := 256*(256*(M*1024))
def kontaktGrenze (M : ℤ) := kovGrenze M * (256*M)

/-- Die Subtraktion zweier nichtnegativer Größen mit derselben Grenze
kann deren gemeinsamen Höchstbetrag nicht überschreiten. -/
private theorem differenz {x y M : ℤ} (a : bereich x M) (b : bereich y M) :
    |x-y| ≤ M := by
  rw [abs_le]
  unfold bereich at *
  omega

theorem zwischenprodukte (M : ℤ) (hM : 0 ≤ M) (xs : List Messung)
    (len : xs.length ≤ 256) (ok : ∀ p ∈ xs, erlaubt M p) (x : ℤ) (neu : bereich x M) :
    let s := lernen xs
    bereich (s.t*s.sxz) (kovGrenze M) ∧ bereich (s.sx*s.sz) (kovGrenze M) ∧
    |kov s| ≤ kovGrenze M ∧ bereich (s.t*x) (256*M) ∧ |s.t*x-s.sx| ≤ 256*M ∧
    |beitrag s x| ≤ kontaktGrenze M := by
  obtain ⟨ht,hx,hz,hxz,_⟩ := zaehler M hM xs len ok
  have a := produkt ht hxz
  have b := produkt hx hz
  rw [show (256*M)*(256*1024) = kovGrenze M by unfold kovGrenze; ring] at b
  have c := differenz a b
  have d := produkt ht neu
  have e := differenz d hx
  refine ⟨a,b,c,d,e,?_⟩
  rw [beitrag, abs_mul]
  exact mul_le_mul c e (abs_nonneg _) ((abs_nonneg _).trans c)

/-- Die Teilmenge T kann jeder Zwischenstand einer Summierung sein,
sofern jeder der 4096 Kanäle höchstens einmal eingegangen ist. -/
theorem teilsumme (M : ℤ) (hM : 0 ≤ M) (xs : Raster → List Messung)
    (len : ∀ j, (xs j).length ≤ 256) (ok : ∀ j, ∀ p ∈ xs j, erlaubt M p)
    (x : Raster → ℤ) (neu : ∀ j, bereich (x j) M) (T : Finset Raster) :
    |∑ j ∈ T, beitrag (lernen (xs j)) (x j)| ≤ 4096 * kontaktGrenze M := by
  have c : (T.card : ℤ) ≤ 4096 := by
    exact_mod_cast (show T.card ≤ 4096 by simpa [Raster] using Finset.card_le_univ T)
  calc
    _ ≤ ∑ j ∈ T, |beitrag (lernen (xs j)) (x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ T, kontaktGrenze M := Finset.sum_le_sum fun j _ =>
      (zwischenprodukte M hM (xs j) (len j) (ok j) (x j) (neu j)).2.2.2.2.2
    _ = (T.card : ℤ) * kontaktGrenze M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right c (by unfold kontaktGrenze kovGrenze; positivity)

theorem eckwerte :
    kovGrenze 255 = 17112760320 ∧ kontaktGrenze 255 = 1117120993689600 ∧
    4096 * kontaktGrenze 255 = 4575727590152601600 ∧
    4096 * kontaktGrenze 51 = 183029103606104064 ∧
    4096 * kontaktGrenze 255 ≤ Int64.maxValue.toInt ∧
    Int64.minValue.toInt ≤ -(4096 * kontaktGrenze 255) := by
  decide +kernel

def passt (y : ℤ) := Int64.minValue.toInt ≤ y ∧ y ≤ Int64.maxValue.toInt

/-- Alle Zwischenwerte der direkten Formel müssen vor einer eventuellen
Multiplikation bereits im ausreichend breiten Typ vorliegen. -/
theorem sicher (xs : List Messung) (len : xs.length ≤ 256)
    (ok : ∀ p ∈ xs, erlaubt 255 p) (x : ℤ) (neu : bereich x 255) :
    let s := lernen xs
    (∀ p ∈ xs, passt (p.1*p.2)) ∧
    ∀ y ∈ [(s.t : ℤ), s.sx, s.sz, s.sxz, s.t*s.sxz, s.sx*s.sz, kov s, s.t*x,
      s.t*x-s.sx, beitrag s x], passt y := by
  obtain ⟨ht,hx,hz,hxz,hp⟩ := zaehler 255 (by decide) xs len ok
  obtain ⟨a,b,c,d,e,f⟩ := zwischenprodukte 255 (by decide) xs len ok x neu
  obtain ⟨_,_,_,_,hi,lo⟩ := eckwerte
  norm_num [kovGrenze,kontaktGrenze,bereich,abs_le] at ht hx hz hxz a b c d e f
  change Int64.minValue.toInt ≤ -4575727590152601600 at lo
  change 4575727590152601600 ≤ Int64.maxValue.toInt at hi
  constructor
  · intro p h
    have := hp p h
    unfold bereich at this
    unfold passt
    omega
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    unfold passt
    omega

theorem summe_sicher (xs : Raster → List Messung)
    (len : ∀ j, (xs j).length ≤ 256) (ok : ∀ j, ∀ p ∈ xs j, erlaubt 255 p)
    (x : Raster → ℤ) (neu : ∀ j, bereich (x j) 255) (T : Finset Raster) :
    passt (∑ j ∈ T, beitrag (lernen (xs j)) (x j)) := by
  obtain ⟨u,v⟩ := abs_le.mp (teilsumme 255 (by decide) xs len ok x neu T)
  obtain ⟨_,_,_,_,hi,lo⟩ := eckwerte
  exact ⟨lo.trans u,v.trans hi⟩

end Research.DendriticCovariance
