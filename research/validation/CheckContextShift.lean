import Mathlib

/-!
H175. Eine feste Zelle, ein fester Lernstand und eine zyklisch verschobene Bildregion.
Die Indizes in Fin (n + 1) durchlaufen alle Verschiebungen einschließlich der
unverschobenen Ansicht 0. D erfasst die Kontakte mit vertikalem Abstand 96,
R die übrigen. Die Sätze betreffen die lokale Abklingrate. Die Zuordnung der
Messwerte zu den Kontakten und die spätere Motorwahl bleiben gesondert zu prüfen.
-/
namespace Research.ContextShift
open Finset

abbrev Reihe (n : ℕ) := Fin (n + 1) → ℤ
variable {n : ℕ}

def strom (D R : Reihe n) : Reihe n := fun s => D s + R s

theorem zerlegung {J : Type} [Fintype J] (abstand : J → ℕ) (u : J → Reihe n)
    (s : Fin (n + 1)) :
    (∑ j, u j s) = strom (fun t => ∑ j with abstand j = 96, u j t)
      (fun t => ∑ j with abstand j ≠ 96, u j t) s :=
  (sum_filter_add_sum_filter_not univ (fun j => abstand j = 96) (fun j => u j s)).symm

def klein (I : Reihe n) := univ.inf' univ_nonempty I
def gross (I : Reihe n) := univ.sup' univ_nonempty I

/-- In der Messung gilt θ = 0. Gleichheit zählt zur langsamen Rate. -/
def langsam (θ x : ℤ) := θ ≤ x

def stabil (I : Reihe n) (θ : ℤ) :=
  ∀ s, langsam θ (I s) ↔ langsam θ (I 0)

theorem stabil_iff (I : Reihe n) (θ : ℤ) :
    stabil I θ ↔ θ ≤ klein I ∨ gross I < θ := by
  simp only [stabil, langsam, klein, gross, le_inf'_iff, sup'_lt_iff, mem_univ, forall_const]
  constructor
  · intro h
    by_cases h₀ : θ ≤ I 0
    · exact Or.inl fun s => (h s).mpr h₀
    · exact Or.inr fun s => lt_of_not_ge (h₀ ∘ (h s).mp)
  · rintro (h | h) s
    · exact iff_of_true (h s) (h 0)
    · exact iff_of_false (not_le_of_gt (h s)) (not_le_of_gt (h 0))

theorem wechsel_iff (I : Reihe n) (θ : ℤ) :
    (∃ s, ¬ (langsam θ (I s) ↔ langsam θ (I 0))) ↔ klein I < θ ∧ θ ≤ gross I := by
  rw [← not_forall, ← stabil, stabil_iff, not_or, not_le, not_lt]

/-- Für Kopieren ist langsamer Abfall gefordert, für Warten schneller.
Die beiden ungünstigsten Verschiebungen dürfen verschieden sein. -/
def trennt (kopie warten : Reihe n) (θ : ℤ) :=
  ∀ s, langsam θ (kopie s) ∧ ¬ langsam θ (warten s)

theorem intervall (kopie warten : Reihe n) (θ : ℤ) :
    trennt kopie warten θ ↔ gross warten < θ ∧ θ ≤ klein kopie := by
  simp only [trennt, langsam, not_le, gross, klein, sup'_lt_iff, le_inf'_iff,
    mem_univ, forall_const, forall_and, and_comm]

theorem trennbar (kopie warten : Reihe n) :
    (∃ θ, trennt kopie warten θ) ↔ gross warten < klein kopie := by
  simp only [intervall]
  exact ⟨fun ⟨_, lo, hi⟩ => lo.trans_le hi, fun h => ⟨klein kopie, h, le_rfl⟩⟩

/-- Ein einzelnes Konfliktpaar aus zwei beliebigen Positionen ist
ein vollständiges Zeugnis dafür, dass keine gemeinsame Schwelle passt. -/
theorem konflikt (kopie warten : Reihe n) :
    (¬ ∃ θ, trennt kopie warten θ) ↔ ∃ s t, kopie s ≤ warten t := by
  rw [trennbar, not_lt]
  constructor
  · intro h
    obtain ⟨s, _, hs⟩ := exists_mem_eq_inf' univ_nonempty kopie
    obtain ⟨t, _, ht⟩ := exists_mem_eq_sup' univ_nonempty warten
    exact ⟨s, t, hs ▸ ht ▸ h⟩
  · rintro ⟨s, t, h⟩
    exact (inf'_le kopie (mem_univ s)).trans (h.trans (le_sup' warten (mem_univ t)))

/-- Für zwei konkrete Positionen muss der negative Reststrom im
halboffenen Intervall zwischen den beiden Teilströmen liegen. -/
theorem tausch (d₀ d₁ r : ℤ) :
    (¬ (langsam 0 (d₁ + r) ↔ langsam 0 (d₀ + r))) ↔
      min d₀ d₁ < -r ∧ -r ≤ max d₀ d₁ := by
  unfold langsam
  omega

/-- Der Teilstrom D variiert, während der andere Teil bei r bleibt.
Für die umgekehrte Kontrolle setzt man R für D und D 0 für r ein. -/
theorem teil_allein (D : Reihe n) (r : ℤ) :
    (∃ s, ¬ (langsam 0 (D s + r) ↔ langsam 0 (D 0 + r))) ↔
      klein D < -r ∧ -r ≤ gross D := by
  simpa only [langsam, neg_le_iff_add_nonneg] using wechsel_iff D (-r)

/-- Bei einer bestimmten Verschiebung sind d und r die Änderungen
gegenüber dem ursprünglichen Strom i. Beide Einzeländerungen können
die alte Rate erhalten, während die Summe die Grenze überschreitet. -/
theorem nur_gemeinsam (i d r : ℤ) :
    ((langsam 0 (i + d) ↔ langsam 0 i) ∧
     (langsam 0 (i + r) ↔ langsam 0 i) ∧
     ¬ (langsam 0 (i + d + r) ↔ langsam 0 i)) ↔
      (0 ≤ i ∧ -i ≤ d ∧ -i ≤ r ∧ d + r < -i) ∨
      (i < 0 ∧ d < -i ∧ r < -i ∧ -i ≤ d + r) := by
  unfold langsam
  omega

/-- Zwei Verschiebungen genügen. Beide Einzelkontrollen bleiben schnell,
die gemeinsame Änderung erreicht genau null und damit die langsame Rate. -/
theorem beispiel :
    ∃ D R : Reihe 1,
      stabil (strom D (fun _ => R 0)) 0 ∧ stabil (strom (fun _ => D 0) R) 0 ∧
      ¬ stabil (strom D R) 0 := by
  refine ⟨![-1, 0], ![-1, 0], ?_⟩
  unfold stabil langsam
  decide

end Research.ContextShift
