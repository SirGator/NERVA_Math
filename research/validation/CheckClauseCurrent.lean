import Mathlib

/-!
H167. Vier Ströme einer lokalen Zelle bei demselben Lernstand.
a, b, c und d entsprechen den Aufgaben 34, 35, 36 und 37 aus H166.
Die Vorzeichen der Kontraste folgen der sichtbaren Satzstellung und
Verbreihenfolge. Die Prüfung betrifft nur die gewählte Abklingrate.
Die Motorik und die Bedeutung der Sätze bleiben offen.
-/
namespace Research.ClauseCurrent

def m (a b c d : ℤ) := a + b + c + d
def s (a b c d : ℤ) := a + b - c - d
def v (a b c d : ℤ) := a - b - c + d
def i (a b c d : ℤ) := a - b + c - d

/-- Bei Gleichheit mit der Schwelle gilt die langsame Rate.
Die Kopieraufträge 34 und 36 sollen diese Rate erhalten. -/
def passt (a b c d θ : ℤ) := θ ≤ a ∧ b < θ ∧ θ ≤ c ∧ d < θ

/-- Die vierfachen Randwerte der beiden Auftragsarten. -/
theorem raender (a b c d : ℤ) :
    m a b c d + i a b c d - |s a b c d + v a b c d| = 4 * min a c ∧
    m a b c d - i a b c d + |s a b c d - v a b c d| = 4 * max b d := by
  simp only [m, i, s, v, abs_eq_max_neg]
  omega

theorem fest (a b c d θ : ℤ) :
    passt a b c d θ ↔
      m a b c d + i a b c d - |s a b c d + v a b c d| ≥ 4 * θ ∧
      m a b c d - i a b c d + |s a b c d - v a b c d| < 4 * θ := by
  rw [(raender a b c d).1, (raender a b c d).2]
  unfold passt
  omega

/-- Bei positivem Abstand ist seine Hälfte genau die Zahl der ganzen
Schwellen von max b d + 1 bis einschließlich min a c. -/
theorem abstand (a b c d : ℤ) :
    i a b c d - max |s a b c d| |v a b c d| = 2 * (min a c - max b d) := by
  simp only [i, s, v, abs_eq_max_neg]
  omega

/-- Auch bei positiver Wechselwirkung kann ein Haupteffekt zu groß sein.
Falls eine gemeinsame Schwelle existiert, genügt min a c als Zeuge. -/
theorem existenz (a b c d : ℤ) :
    (∃ θ, passt a b c d θ) ↔ i a b c d > max |s a b c d| |v a b c d| := by
  have h := abstand a b c d
  constructor
  · rintro ⟨θ, ha, hb, hc, hd⟩
    omega
  · intro gut
    exact ⟨min a c, by unfold passt; omega⟩

variable {J : Type} [Fintype J]

/-- C ist der gespeicherte lokale Koeffizient je Kontakt, SX die
Summe der früheren Bildwerte. Beide sowie n sind für alle Bilder
gleich. Es wird über alle endlichen Eingangskanäle summiert. -/
def D (n : ℕ) (C SX x : J → ℤ) := ∑ j, C j * ((n : ℤ) * x j - SX j)

/-- Die Zentrierung entfällt aus dem Wechselwirkungskontrast.
Der gelernte Koeffizient C bleibt dabei erhalten. -/
theorem zerlegung (n : ℕ) (C SX x34 x35 x36 x37 : J → ℤ) :
    i (D n C SX x34) (D n C SX x35) (D n C SX x36) (D n C SX x37) =
      (n : ℤ) * ∑ j, C j * (x34 j - x35 j + x36 j - x37 j) := by
  simp only [i, D, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Ohne Wechselwirkung in irgendeinem Eingangskanal kann die lokale
lineare Ablesung die vier Raten mit keiner festen Schwelle trennen. -/
theorem ohne_wechselwirkung (n : ℕ) (C SX x34 x35 x36 x37 : J → ℤ)
    (gleich : ∀ j, x34 j + x36 j = x35 j + x37 j) :
    ¬ ∃ θ, passt (D n C SX x34) (D n C SX x35) (D n C SX x36) (D n C SX x37) θ := by
  have null (j : J) : x34 j - x35 j + x36 j - x37 j = 0 := by
    have := gleich j
    omega
  rw [existenz, zerlegung]
  simp only [null, mul_zero, Finset.sum_const_zero]
  exact not_lt_of_ge (le_max_of_le_left (abs_nonneg _))

end Research.ClauseCurrent
