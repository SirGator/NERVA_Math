import Mathlib

/-!
H266. Die beiden natürlichen Differenzen sind bei null abgeschnitten.
Jede beobachtete Lage besitzt eine zulässige Reichweite je Seite.
Die Zusicherung gilt nur für die in die Kalibrierung eingegangenen
Lagen. Bei umgekehrten Grenzen kann der gespiegelte Vergleich scheitern.
-/
namespace Research.MarginContrast

def rand (l r : ℕ) := (2 + (l-r),2 + (r-l))

theorem spiegelung (l r : ℕ) : rand r l = (rand l r).swap := rfl

theorem grundrand (l : ℕ) : rand l l = (2,2) := by simp [rand]

theorem grenzen {l r : ℕ} (a : 2 ≤ l) (b : 2 ≤ r) :
    2 ≤ (rand l r).1 ∧ (rand l r).1 ≤ l ∧
    2 ≤ (rand l r).2 ∧ (rand l r).2 ≤ r ∧
    ((rand l r).1 = 2 ∨ (rand l r).2 = 2) := by
  simp only [rand]
  omega

theorem erhalt {I : Type} (L R : I → ℕ) (l r : ℕ)
    (a : 2 ≤ l) (b : 2 ≤ r) (links : ∀ i, l ≤ L i) (rechts : ∀ i, r ≤ R i) :
    ∀ i, (rand l r).1 ≤ L i ∧ (rand l r).2 ≤ R i := by
  obtain ⟨_,hl,_,hr,_⟩ := grenzen a b
  exact fun i => ⟨hl.trans (links i),hr.trans (rechts i)⟩

theorem gemeinsame_erweiterung (l r k : ℕ) :
    rand (l+k) (r+k) = rand l r := by
  unfold rand
  apply Prod.ext <;> simp only <;> omega

/-- Bedingung für erhaltene Lage bei gespiegeltem Rand.
Eine gegenüberliegende Reichweite genügt im Allgemeinen nicht. -/
theorem gespiegelt (l r : ℕ) :
    ((rand r l).1 ≤ l ∧ (rand r l).2 ≤ r) ↔
      (r + 2 ≤ 2*l ∧ l + 2 ≤ 2*r) := by
  simp only [rand]
  omega

end Research.MarginContrast
