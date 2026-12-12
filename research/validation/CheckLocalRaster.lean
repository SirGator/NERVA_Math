import Mathlib

/-!
H151. Ein Feld enthält ganzzahlige Pixelwerte. Die Feldgrößen dürfen
sich unterscheiden. Die Aussagen gelten für exakte Summen und Division
mit Abrundung. Bei f32 kann die Reihenfolge der Addition relevant sein.
Andere Rezeptoren, ein abweichender Anfangszustand und die wirkliche
Motorwahl werden hier nicht modelliert.
-/
namespace Research.LocalRaster

variable {J Antwort : Type}

abbrev Raster (J : Type) := J → List ℤ

def lokal (A B : Raster J) := ∀ j, (A j).Perm (B j)

def mittel (feld : List ℤ) := feld.sum / (feld.length : ℤ)
def helligkeit (A : Raster J) := fun j => mittel (A j)

/-- Für jedes nichtleere Feld liegt der Quotient zwischen den
benachbarten ganzzahligen Stufen, mit der unteren Grenze eingeschlossen. -/
theorem abgerundet (feld : List ℤ) (positiv : 0 < feld.length) :
    mittel feld * feld.length ≤ feld.sum ∧
    feld.sum < (mittel feld + 1) * feld.length := by
  have n : (0 : ℤ) < feld.length := by exact_mod_cast positiv
  have a := Int.emod_nonneg feld.sum n.ne'
  have b := Int.emod_lt_of_pos feld.sum n
  have c := Int.emod_add_mul_ediv feld.sum feld.length
  unfold mittel
  constructor <;> linarith

theorem felder (A B : Raster J) (h : lokal A B) (j : J) :
    (A j).length = (B j).length ∧ (A j).sum = (B j).sum ∧
    mittel (A j) = mittel (B j) := by
  refine ⟨(h j).length_eq, (h j).sum_eq, ?_⟩
  rw [mittel, mittel, (h j).sum_eq, (h j).length_eq]

theorem rastergleich (A B : Raster J) (h : lokal A B) :
    helligkeit A = helligkeit B :=
  funext fun j => (felder A B h j).2.2

/-- Der Leser kann beliebig viele Felder gemeinsam auswerten. J kann
auch Paare aus Bildzeit und Ort enthalten. -/
theorem ablesung (A B : Raster J) (h : lokal A B) (lesen : (J → ℤ) → Antwort) :
    lesen (helligkeit A) = lesen (helligkeit B) :=
  congrArg lesen (rastergleich A B h)

theorem unvereinbar (A B : Raster J) (h : lokal A B) (lesen : (J → ℤ) → Antwort)
    (a b : Antwort) (verschieden : a ≠ b) :
    ¬ (lesen (helligkeit A) = a ∧ lesen (helligkeit B) = b) := by
  rintro ⟨ha,hb⟩
  exact verschieden (ha.symm.trans ((ablesung A B h lesen).trans hb))

/-- Dieselben Summen bei verschiedener Feldgröße garantieren keine
gleichen Mittelwerte. Ein ortsempfindlicher Rezeptor kann selbst
bei gleicher Größe noch eine lokale Vertauschung erkennen. -/
theorem grenzen :
    ([0, 2] : List ℤ).sum = [2].sum ∧ mittel [0, 2] ≠ mittel [2] ∧
    ([0, 2] : List ℤ).Perm [2, 0] ∧ mittel [0, 2] = mittel [2, 0] ∧
    ([0, 2] : List ℤ).head? ≠ [2, 0].head? := by
  exact ⟨rfl, by decide, List.Perm.swap _ _ _, rfl, by decide⟩

end Research.LocalRaster
