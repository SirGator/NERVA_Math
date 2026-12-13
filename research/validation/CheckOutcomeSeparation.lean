import Mathlib

/-!
H205. Die Messannahmen beziehen sich auf die visuellen Folgen
von Enter nach ls und pwd in H203. Eine einzelne lokale Bahn liest
ihre leitenden Kontakte vor dem Lernen. Es gibt keinen Kopieabzug.
Die Anhebung ist eine mathematische Diagnose für beliebige Mengen
leitender Kontakte. Sie wird hier weder gelernt noch eingesetzt.
Eine Aussage zur Tastenwahl oder zur Erreichbarkeit einer solchen
Kontaktmenge durch konkreten Unterricht folgt daraus nicht.
-/
namespace Research.OutcomeSeparation
open Finset
open scoped symmDiff

variable {I : Type} [DecidableEq I]

def abstand (X Y : Finset I) := (X ∆ Y).card
def antrieb (X L : Finset I) : ℤ := (X.card : ℤ) - 16 * abstand X L
def radius (X : Finset I) (b : ℤ) := ((X.card : ℤ) + b - 8) / 16

/-- Ein negativer Radius schließt selbst einen exakten Treffer aus. -/
theorem schwelle (X L : Finset I) (b : ℤ) :
    8 ≤ antrieb X L + b ↔ (abstand X L : ℤ) ≤ radius X b := by
  unfold antrieb radius
  omega

theorem dreieck (X Y L : Finset I) :
    abstand X Y ≤ abstand X L + abstand Y L := by
  have h : X ∆ Y ⊆ (X ∆ L) ∪ (L ∆ Y) := symmDiff_triangle X L Y
  rw [symmDiff_comm L Y] at h
  exact (card_le_card h).trans (card_union_le _ _)

/-- Man kippt k der unterschiedlichen Merkmale von X in Richtung Y.
Jeder ganzzahlige Zwischenabstand ist dadurch realisierbar. -/
theorem zwischen (X Y : Finset I) (k : ℕ) (hk : k ≤ abstand X Y) :
    ∃ L, abstand X L = k ∧ abstand Y L = abstand X Y - k := by
  obtain ⟨T, ht, hc⟩ := exists_subset_card_eq (s := X ∆ Y) hk
  refine ⟨X ∆ T, ?_, ?_⟩
  · rw [abstand, symmDiff_symmDiff_cancel_left, hc]
  · have eq : Y ∆ (X ∆ T) = (X ∆ Y) \ T := by
      rw [← symmDiff_assoc, symmDiff_comm Y X, symmDiff_comm (X ∆ Y),
        symmDiff_of_le (show T ≤ X ∆ Y from ht)]
    rw [abstand, eq, card_sdiff_of_subset ht, hc]
    rfl

/-- Nichtnegative Radien und die Dreiecksbedingung sind zusammen
notwendig und hinreichend. Auch verschiedene Zuschläge sind erlaubt. -/
theorem gemeinsam (X Y : Finset I) (a b : ℤ) :
    (∃ L, 8 ≤ antrieb X L + a ∧ 8 ≤ antrieb Y L + b) ↔
      0 ≤ radius X a ∧ 0 ≤ radius Y b ∧
        (abstand X Y : ℤ) ≤ radius X a + radius Y b := by
  simp only [schwelle]
  constructor
  · rintro ⟨L, hx, hy⟩
    have := dreieck X Y L
    omega
  · rintro ⟨hx, hy, hd⟩
    let k := min (abstand X Y) (radius X a).toNat
    obtain ⟨L, hl, hr⟩ := zwischen X Y k (min_le_left _ _)
    refine ⟨L, ?_⟩
    unfold k at *
    omega

section Messwerte

variable {X Y : Finset I} (hx : X.card = 247) (hy : Y.card = 222)
  (hd : abstand X Y = 39)

include hx hy in
omit [DecidableEq I] in
theorem radien : radius X 0 = 14 ∧ radius Y 0 = 13 := by
  rw [radius, radius, hx, hy]
  decide

include hx hy hd

theorem ausschluss (L : Finset I) : ¬ (8 ≤ antrieb X L ∧ 8 ≤ antrieb Y L) := by
  obtain ⟨a, b⟩ := radien hx hy
  have h := (gemeinsam X Y 0 0).mp
  simp only [add_zero, a, b, hd] at h
  exact fun hp => (by decide : ¬ ((39 : ℕ) : ℤ) ≤ 14 + 13) (h ⟨L, hp⟩).2.2

/-- Auch bei zwei veränderlichen Leitungen verlangt der Abstand
der beiden Bilder mindestens zwölf geänderte Schaltzustände. -/
theorem aenderung (L M : Finset I) (hl : 8 ≤ antrieb X L) (hm : 8 ≤ antrieb Y M) :
    12 ≤ abstand L M := by
  have h₁ := dreieck X Y L
  have h₂ := dreieck Y L M
  unfold antrieb at hl hm
  omega

/-- Für frei wählbare Mengen ist auch die Schranke zwölf scharf. -/
theorem zwoelf :
    ∃ L M, 8 ≤ antrieb X L ∧ 8 ≤ antrieb Y M ∧ abstand L M = 12 := by
  obtain ⟨L, hl, hr⟩ := zwischen X Y 14 (by omega)
  obtain ⟨M, hm, hn⟩ := zwischen Y L 13 (by omega)
  refine ⟨L, M, ?_⟩
  unfold antrieb
  omega

/-- Der beste kleinere der beiden Antriebe ist höchstens −82.
Die ganzzahligen Abstände erzwingen diese engere Schranke. -/
theorem grenze (L : Finset I) : antrieb X L ≤ -82 ∨ antrieb Y L ≤ -82 := by
  have := dreieck X Y L
  unfold antrieb
  omega

theorem erreichbar :
    ∃ L, abstand X L = 20 ∧ abstand Y L = 19 ∧
      antrieb X L = -73 ∧ antrieb Y L = -82 := by
  obtain ⟨L, hl, hr⟩ := zwischen X Y 20 (by omega)
  refine ⟨L, hl, ?_⟩
  unfold antrieb
  omega

/-- Exakt 90 zusätzliche Einheiten genügen für die Werte 17 und 8.
Selbst wenn man reelle Zuschläge zulässt, reicht kein kleinerer. -/
theorem anhebung (b : ℝ) :
    (∃ L, 8 ≤ (antrieb X L : ℝ) + b ∧ 8 ≤ (antrieb Y L : ℝ) + b) ↔ 90 ≤ b := by
  constructor
  · rintro ⟨L, hl, hr⟩
    rcases grenze hx hy hd L with h | h
    · have h' : (antrieb X L : ℝ) ≤ -82 := by exact_mod_cast h
      linarith
    · have h' : (antrieb Y L : ℝ) ≤ -82 := by exact_mod_cast h
      linarith
  · intro h
    obtain ⟨L, _, _, hl, hr⟩ := erreichbar hx hy hd
    refine ⟨L, ?_⟩
    rw [hl, hr]
    norm_num
    constructor <;> linarith

end Messwerte

section Vorfuehrung

variable {S : Type} (lernen : S → Finset I → S)

/-- Das Bit bezieht sich ausschließlich auf die eigene ausgeführte
Taste dieser Bahn. Externe Vorführungen liefern keine eigene Kopie. -/
def schritt (s : S) (x : Finset I × Bool) := if x.2 then lernen s x.1 else s

omit [DecidableEq I] in
theorem passiv (s : S) (xs : List (Finset I × Bool))
    (h : ∀ x ∈ xs, x.2 = false) : xs.foldl (schritt lernen) s = s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h₀ := h x (List.mem_cons_self ..)
    simpa only [List.foldl_cons, schritt, h₀, Bool.false_eq_true, ite_false] using
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Zwischen den beiden Auslesungen dürfen beliebig viele weitere
Bilder liegen. Ohne Kopie bleibt die lokale Leitung über alle diese
Schritte fest. Beide Vorführungen werden ohne Eigenhemmung gelesen. -/
theorem vorfuehrung (leitung : S → Finset I) (s : S) (X Y : Finset I)
    (hx : X.card = 247) (hy : Y.card = 222) (hd : abstand X Y = 39)
    (xs : List (Finset I × Bool)) (h : ∀ x ∈ xs, x.2 = false) :
    ¬ (8 ≤ antrieb X (leitung s) ∧
      8 ≤ antrieb Y (leitung (((X,false) :: xs).foldl (schritt lernen) s))) := by
  rw [List.foldl_cons]
  change ¬ (8 ≤ antrieb X (leitung s) ∧
    8 ≤ antrieb Y (leitung (xs.foldl (schritt lernen) s)))
  rw [passiv lernen s xs h]
  exact ausschluss hx hy hd _

end Vorfuehrung
end Research.OutcomeSeparation
