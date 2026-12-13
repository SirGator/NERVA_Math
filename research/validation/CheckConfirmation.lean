import Mathlib

/-!
H188. Eine diskrete lokale Bestätigung für einen einzelnen Kontakt.
Der Richtungsimpuls und der Koeffizient vor und nach dem Lernschritt
sind Eingaben. Die Regel hat weder Zugriff auf eine Aufgabe noch auf
deren Bewertung. Die Sätze untersuchen die zusätzliche Dynamik bei
gegebenen Eingaben. Sie beweisen keine Bedeutung eines Impulses und
keine motorische Entscheidung.
-/
namespace Research.Confirmation

structure Zustand where
  pos : ℕ
  neg : ℕ
  q : ℕ
  B : ℤ
  deriving DecidableEq

structure Reiz where
  alt : ℤ
  neu : ℤ
  d : ℤ
  deriving DecidableEq

def start : Zustand := ⟨0, 0, 0, 0⟩

def spur (s : Zustand) (d : ℤ) := if d = 1 then s.pos else if d = -1 then s.neg else 0

/-- Die Abfrage der Spur erfolgt vor dem aktuellen Impuls. -/
abbrev bestaetigt (s : Zustand) (x : Reiz) :=
  x.d ≠ 0 ∧ 0 < spur s x.d ∧ Int.sign x.alt = x.d

def schritt (s : Zustand) (x : Reiz) : Zustand :=
  ⟨if x.d = 1 then 2 else s.pos - 1, if x.d = -1 then 2 else s.neg - 1,
   if bestaetigt s x then min 8 (s.q + 2) else s.q - 1,
   if bestaetigt s x then x.alt else s.B⟩

def zusatz (s : Zustand) : ℤ := (s.q : ℤ) * s.B

def nachher (s : Zustand) (x : Reiz) : ℤ := 8 * x.neu + zusatz (schritt s x)

def gueltig (m : ℤ) (s : Zustand) :=
  s.pos ≤ 2 ∧ s.neg ≤ 2 ∧ s.q ≤ 8 ∧ |s.B| ≤ m

def erlaubt (m : ℤ) (x : Reiz) :=
  |x.alt| ≤ m ∧ |x.neu| ≤ m ∧ (x.d = -1 ∨ x.d = 0 ∨ x.d = 1)

section Auswahl

theorem erster_impuls (x : Reiz) : ¬ bestaetigt start x := by
  simp [bestaetigt, spur, start]

theorem keine_bestaetigung (s : Zustand) (x : Reiz)
    (h : x.d = 0 ∨ spur s x.d = 0 ∨ Int.sign x.alt ≠ x.d) :
    ¬ bestaetigt s x := by
  rintro ⟨hd, hp, hc⟩
  rcases h with h | h | h
  · exact hd h
  · exact hp.ne' h
  · exact h hc

theorem wachstum (s : Zustand) (x : Reiz) :
    s.q < (schritt s x).q ↔ bestaetigt s x ∧ s.q < 8 := by
  by_cases h : bestaetigt s x
  · simp only [schritt, ite_eq_left h]
    exact ⟨fun hq => ⟨h, by omega⟩, fun ⟨_, hq⟩ => by omega⟩
  · simp only [schritt, ite_eq_right h]
    exact ⟨fun hq => by omega, fun hh => (h hh.1).elim⟩

/-- Ohne Bestätigung kann der Betrag des Zusatzes auch bei einer
Änderung des Grundkoeffizienten nur gleich bleiben oder abnehmen. -/
theorem abklingen (s : Zustand) (x : Reiz) (h : ¬ bestaetigt s x) :
    (schritt s x).q = s.q - 1 ∧ (schritt s x).B = s.B ∧
      |zusatz (schritt s x)| ≤ |zusatz s| := by
  simp only [zusatz, schritt, ite_eq_right h, abs_mul, Nat.abs_cast, true_and]
  exact mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _)

/-- Ein bisheriger Wert von B wird auch bei voller Stärke ersetzt.
Das Vorzeichen des neuen Zusatzes ist das der bestätigten Richtung. -/
theorem ersetzen (s : Zustand) (x : Reiz) (h : bestaetigt s x) :
    (schritt s x).B = x.alt ∧ (schritt s x).q = min 8 (s.q + 2) ∧
      Int.sign (zusatz (schritt s x)) = x.d := by
  have pos : (0 : ℤ) < (min 8 (s.q + 2) : ℕ) := by omega
  simp only [zusatz, schritt, ite_eq_left h, Int.sign_mul, Int.sign_eq_one_of_pos pos,
    one_mul, true_and]
  exact h.2.2

/-- Selbst bei einem alten Zusatz mit falschem Vorzeichen genügen
zwei aufeinanderfolgende Impulse der neuen Richtung, wenn der
Grundkoeffizient vor dem zweiten Impuls bereits zu ihr passt. -/
theorem korrektur (s : Zustand) (x y : Reiz) (h : x.d = y.d)
    (hd : y.d = -1 ∨ y.d = 1) (hc : Int.sign y.alt = y.d) :
    (schritt (schritt s x) y).B = y.alt ∧
      Int.sign (zusatz (schritt (schritt s x) y)) = y.d := by
  have hb : bestaetigt (schritt s x) y := by
    rcases hd with hd | hd <;> simp [bestaetigt, spur, schritt, h, hd, hc]
  exact ⟨(ersetzen _ _ hb).1, (ersetzen _ _ hb).2.2⟩

end Auswahl

section Zeit

/-- Nach zwei Schritten hängt die zeitliche Zuordnung nur noch von
den letzten beiden Richtungen ab. Auch ein Gegenimpuls in der Mitte
löscht die erste Spur noch nicht vollständig. -/
theorem zeitfenster (s : Zustand) (hp : s.pos ≤ 2) (hn : s.neg ≤ 2)
    (x y z : Reiz) (hd : z.d = -1 ∨ z.d = 0 ∨ z.d = 1) :
    bestaetigt (schritt (schritt s x) y) z ↔
      z.d ≠ 0 ∧ (x.d = z.d ∨ y.d = z.d) ∧ Int.sign z.alt = z.d := by
  rcases hd with hd | hd | hd
  · by_cases hx : x.d = -1 <;> by_cases hy : y.d = -1 <;>
      simp [bestaetigt, spur, schritt, hd, hx, hy, Nat.sub_sub, Nat.sub_eq_zero_of_le hn]
  · simp [bestaetigt, hd]
  · by_cases hx : x.d = 1 <;> by_cases hy : y.d = 1 <;>
      simp [bestaetigt, spur, schritt, hd, hx, hy, Nat.sub_sub, Nat.sub_eq_zero_of_le hp]

/-- Zwei verschiedene Geschichten hinterlassen vor der Bestätigung
denselben vollständigen Zusatzspeicher. Ob ein oder zwei passende
Impulse vorausgingen, ist an ihm allein nicht ablesbar. -/
theorem mehrdeutig :
    let a := schritt (schritt start ⟨-2,-1,1⟩) ⟨-1,1,1⟩
    let b := schritt (schritt start ⟨-2,-2,0⟩) ⟨-2,1,1⟩
    a = b ∧ bestaetigt a ⟨1,2,1⟩ ∧ bestaetigt b ⟨1,2,1⟩ := by
  decide

def ohne : Zustand → List Reiz → Prop
  | _, [] => True
  | s, x :: xs => ¬ bestaetigt s x ∧ ohne (schritt s x) xs

theorem abbau (s : Zustand) (xs : List Reiz) (h : ohne s xs) :
    (xs.foldl schritt s).q = s.q - xs.length ∧ (xs.foldl schritt s).B = s.B := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hq, hb, _⟩ := abklingen s x h.1
    obtain ⟨iq, ib⟩ := ih (schritt s x) h.2
    rw [List.foldl_cons, List.length_cons, iq, ib, hq, hb]
    exact ⟨by omega, rfl⟩

/-- Der gespeicherte Wert B bleibt erhalten. Nach acht Schritten
ohne Bestätigung hat er kein Gewicht mehr in der Auslese. -/
theorem vergessen (s : Zustand) (xs : List Reiz) (hq : s.q ≤ 8)
    (h : ohne s xs) (hl : 8 ≤ xs.length) :
    (xs.foldl schritt s).q = 0 ∧ (xs.foldl schritt s).B = s.B ∧
      zusatz (xs.foldl schritt s) = 0 := by
  obtain ⟨h₁, h₂⟩ := abbau s xs h
  have null := h₁.trans (Nat.sub_eq_zero_of_le (hq.trans hl))
  exact ⟨null, h₂, by simp [zusatz, null]⟩

end Zeit

section Grenzen

theorem erhaltung (m : ℤ) (s : Zustand) (x : Reiz) (hs : gueltig m s) (hx : erlaubt m x) :
    gueltig m (schritt s x) := by
  obtain ⟨hp, hn, hq, hB⟩ := hs
  have ha := hx.1
  simp only [gueltig, schritt]
  split_ifs <;> omega

/-- Für jedes endliche Präfix genügen beschränkte Eingabekoeffizienten.
Die Grenze des MM-Zählers selbst wird dadurch nicht verlängert. -/
theorem beliebig_lang (m : ℤ) (s : Zustand) (xs : List Reiz) (hs : gueltig m s)
    (hx : ∀ x ∈ xs, erlaubt m x) : gueltig m (xs.foldl schritt s) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih =>
    exact ih _ (erhaltung m s x hs (hx x (by simp))) (fun y hy => hx y (by simp [hy]))

theorem beschraenkt (m : ℤ) (s : Zustand) (hs : gueltig m s) : |zusatz s| ≤ 8*m := by
  rw [zusatz, abs_mul, Nat.abs_cast]
  exact mul_le_mul (by exact_mod_cast hs.2.2.1) hs.2.2.2 (abs_nonneg _) (by decide)

theorem auslese (m : ℤ) (s : Zustand) (x : Reiz) (hs : gueltig m s) (hx : erlaubt m x) :
    |nachher s x| ≤ 16*m := by
  have hb := beschraenkt m _ (erhaltung m s x hs hx)
  have hc := hx.2.1
  rw [nachher, abs_le]
  rw [abs_le] at hb hc
  omega

/-- Konservative Schranke des MM-Koeffizienten bei höchstens
288 Bildern, Bildwerten bis 255 und binärer Erregung. -/
def M : ℤ := 288^2 * 255

theorem mm (n X Z P : ℤ) (hn : 0 ≤ n ∧ n ≤ 288) (hx : 0 ≤ X ∧ X ≤ 255*n)
    (hz : 0 ≤ Z ∧ Z ≤ n) (hp : 0 ≤ P ∧ P ≤ 255*n) : |n*P - X*Z| ≤ M := by
  have a : n*P ≤ M := by
    change n * P ≤ 288 * (288 * 255)
    exact mul_le_mul hn.2 (show P ≤ 288*255 by omega) hp.1 (by decide)
  have b : X*Z ≤ M := by
    change X * Z ≤ 288 * 255 * 288
    exact mul_le_mul (show X ≤ 288*255 by omega) (hz.2.trans hn.2) hz.1 (by decide)
  have ha := mul_nonneg hn.1 hp.1
  have hb := mul_nonneg hx.1 hz.1
  rw [abs_le]
  omega

abbrev Kanal := Fin 4096

/-- Jede Teilsumme der Vorzeichenauslese bei beliebiger Reihenfolge
ohne Doppelzählung liegt im darstellbaren Bereich von Int64.
Die Rechnung setzt überlauffrei gebildete Einzelprodukte voraus. -/
theorem teilsumme (s : Kanal → Zustand) (x : Kanal → Reiz) (Y : Kanal → ℤ)
    (hs : ∀ j, gueltig M (s j)) (hx : ∀ j, erlaubt M (x j)) (T : Finset Kanal) :
    let I := ∑ j ∈ T, nachher (s j) (x j) * Int.sign (Y j)
    |I| ≤ 1386133585920 ∧ Int64.minValue.toInt ≤ I ∧ I ≤ Int64.maxValue.toInt := by
  have card : (T.card : ℤ) ≤ 4096 := by
    exact_mod_cast (show T.card ≤ 4096 by simpa [Kanal] using Finset.card_le_univ T)
  have h : |∑ j ∈ T, nachher (s j) (x j) * Int.sign (Y j)| ≤ 4096 * (16*M) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ T, 16*M := by
        apply Finset.sum_le_sum
        intro j _
        have a := auslese M (s j) (x j) (hs j) (hx j)
        rcases Int.sign_trichotomy (Y j) with hy | hy | hy
        · rwa [hy, mul_one]
        · rw [hy, mul_zero, abs_zero]
          decide
        · rwa [hy, mul_neg_one, abs_neg]
      _ = (T.card : ℤ) * (16*M) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right card (by decide)
  exact ⟨h, (show Int64.minValue.toInt ≤ -(4096 * (16*M)) by decide).trans (abs_le.mp h).1,
    (abs_le.mp h).2.trans (by decide)⟩

end Grenzen

section MM

/- X, Z und P sind die bisherigen Summen von x, z und x*z.
Im Versuch ist z binär. Für beliebige ganze Zahlen sind die
folgenden Algebra-Identitäten ebenfalls gültig. -/
variable (n X Z P x z : ℤ)

def C := n*P - X*Z

def impuls := if 0 < x ∧ z = 1 ∧ Z < n then Int.sign (n*x - X) else 0

def beobachtung : Reiz :=
  ⟨C n X Z P, C (n+1) (X+x) (Z+z) (P+x*z), impuls n X Z x z⟩

theorem inaktiv (s : Zustand) (h : x = 0 ∨ z = 0 ∨ n ≤ Z ∨ n*x = X) :
    let r := beobachtung n X Z P x z
    r.d = 0 ∧ ¬ bestaetigt s r ∧ |zusatz (schritt s r)| ≤ |zusatz s| := by
  have hd : (beobachtung n X Z P x z).d = 0 := by
    change impuls n X Z x z = 0
    unfold impuls
    split
    · rw [show n*x = X by omega, sub_self, Int.sign_zero]
    · rfl
  have hn := keine_bestaetigung s _ (Or.inl hd)
  exact ⟨hd, hn, (abklingen s _ hn).2.2⟩

theorem richtung (h : impuls n X Z x z ≠ 0) :
    Int.sign ((n*x - X) * (n*z - Z)) = impuls n X Z x z := by
  unfold impuls at h ⊢
  split
  · next ha =>
      have pos : 0 < n*z - Z := by rw [ha.2.1, mul_one]; exact sub_pos.mpr ha.2.2
      rw [Int.sign_mul, Int.sign_eq_one_of_pos pos, mul_one]
  · next ha => exact (h (ite_eq_right ha)).elim

theorem aenderung :
    let r := beobachtung n X Z P x z
    n * (r.neu - r.alt) = r.alt + (n*x - X) * (n*z - Z) := by
  simp only [beobachtung, C]
  ring

/-- Auch ohne Zusatz nimmt der Betrag bei einer Bestätigung zu.
Beide Summanden der Änderungsformel zeigen in dieselbe Richtung. -/
theorem grundanstieg (s : Zustand) (hn : 0 < n)
    (h : bestaetigt s (beobachtung n X Z P x z)) :
    let r := beobachtung n X Z P x z
    Int.sign r.neu = r.d ∧ |r.alt| < |r.neu| := by
  let r := beobachtung n X Z P x z
  let p := (n*x - X) * (n*z - Z)
  have hp : Int.sign p = r.d := richtung n X Z x z h.1
  have ha : Int.sign r.alt = r.d := h.2.2
  have eq : n * (r.neu - r.alt) = r.alt + p := aenderung n X Z P x z
  change Int.sign r.neu = r.d ∧ |r.alt| < |r.neu|
  rcases Int.sign_trichotomy r.alt with h₁ | h₁ | h₁
  · have hd : r.d = 1 := ha.symm.trans h₁
    have a := Int.sign_eq_one_iff_pos.mp h₁
    have b := Int.sign_eq_one_iff_pos.mp (hp.trans hd)
    have d := (mul_pos_iff_of_pos_left hn).mp (eq.symm ▸ add_pos a b : 0 < n * (r.neu - r.alt))
    have t := a.trans (sub_pos.mp d)
    rw [Int.sign_eq_one_of_pos t, hd, abs_of_pos a, abs_of_pos t]
    exact ⟨rfl, sub_pos.mp d⟩
  · exact (h.1 (ha.symm.trans h₁)).elim
  · have hd : r.d = -1 := ha.symm.trans h₁
    have a := Int.sign_eq_neg_one_iff_neg.mp h₁
    have b := Int.sign_eq_neg_one_iff_neg.mp (hp.trans hd)
    have neg : n * (r.neu - r.alt) < 0 := eq.symm ▸ add_neg a b
    have d : r.neu - r.alt < 0 := lt_of_not_ge fun h' => neg.not_ge (mul_nonneg hn.le h')
    have t := (sub_neg.mp d).trans a
    rw [Int.sign_eq_neg_one_of_neg t, hd, abs_of_neg a, abs_of_neg t]
    exact ⟨rfl, neg_lt_neg (sub_neg.mp d)⟩

/-- Der bestätigte Zusatz verstärkt am aktuellen Schritt den Betrag
des schon aktualisierten Koeffizienten, ohne sein Vorzeichen zu ändern. -/
theorem stabilisierung (s : Zustand) (hn : 0 < n)
    (h : bestaetigt s (beobachtung n X Z P x z)) :
    let r := beobachtung n X Z P x z
    Int.sign (nachher s r) = Int.sign r.neu ∧
      |nachher s r| = 8 * |r.neu| + |zusatz (schritt s r)| ∧
      8 * |r.neu| < |nachher s r| := by
  let r := beobachtung n X Z P x z
  have hb : Int.sign (zusatz (schritt s r)) = r.d := (ersetzen s r h).2.2
  have ha : Int.sign r.neu = r.d := (grundanstieg n X Z P x z s hn h).1
  change Int.sign (nachher s r) = Int.sign r.neu ∧
    |nachher s r| = 8 * |r.neu| + |zusatz (schritt s r)| ∧ 8 * |r.neu| < |nachher s r|
  rcases Int.sign_trichotomy r.neu with h₁ | h₁ | h₁
  · have a := Int.sign_eq_one_iff_pos.mp h₁
    have b := Int.sign_eq_one_iff_pos.mp (hb.trans (ha.symm.trans h₁))
    have t : 0 < nachher s r := by unfold nachher; omega
    rw [Int.sign_eq_one_of_pos t, h₁, abs_of_pos t, abs_of_pos a, abs_of_pos b]
    unfold nachher
    omega
  · exact (h.1 (ha.symm.trans h₁)).elim
  · have a := Int.sign_eq_neg_one_iff_neg.mp h₁
    have b := Int.sign_eq_neg_one_iff_neg.mp (hb.trans (ha.symm.trans h₁))
    have t : nachher s r < 0 := by unfold nachher; omega
    rw [Int.sign_eq_neg_one_of_neg t, h₁, abs_of_neg t, abs_of_neg a, abs_of_neg b]
    unfold nachher
    omega

end MM

section Gegenproben

/- Rechenbeispiele mit den beiden anfänglichen Beobachtungen
(0,0) und (16,1). Der Zusatzspeicher ist anfangs leer.
Die Zahlen sind synthetisch und keine Aufzeichnung aus der VM. -/
private def a := beobachtung 2 16 1 16 16 1
private def b := beobachtung 3 32 2 32 16 1
private def zweimal := schritt (schritt start a) b

/-- Auch eine bloße Verdopplung von (16,1) liefert eine Bestätigung.
Die Herkunft der Wiederholung ist im lokalen Eingang nicht enthalten. -/
theorem verdopplung :
    zusatz (schritt start a) = 0 ∧ bestaetigt (schritt start a) b ∧
      zweimal.q = 2 ∧ zweimal.B = 32 ∧ zusatz zweimal = 64 := by
  decide

/-- Stille beider Enden baut den Zusatz ab. Trotzdem kann der
Gesamtbetrag durch die unveränderte Grundregel steigen. -/
theorem stille :
    let c := beobachtung 4 48 3 48 0 0
    c.d = 0 ∧ zusatz (schritt zweimal c) = 32 ∧
      nachher (schritt start a) b = 448 ∧ nachher zweimal c = 800 := by
  decide

/-- Ein alter Zusatz kann einen späteren Vorzeichenwechsel vorübergehend
verdecken. Nach zwei aktiven Gegenimpulsen ist der Zusatz selbst negativ. -/
theorem verzoegerung :
    let c := beobachtung 4 48 3 48 33 0
    let e := beobachtung 5 81 3 48 1 1
    let f := beobachtung 6 82 4 49 1 1
    let s := schritt (schritt zweimal c) e
    c.neu = -3 ∧ nachher zweimal c = 8 ∧
      e.d = -1 ∧ f.d = -1 ∧ bestaetigt s f ∧
      zusatz (schritt s f) = -68 ∧ nachher s f = -588 := by
  decide

end Gegenproben

end Research.Confirmation
