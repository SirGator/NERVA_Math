import Mathlib

/-!
H190. Jeder Eintrag enthält bereits den verzögerten Bildwert x und
die zugehörige lokale Erregung z. Die Umordnung gilt für ganze Paare.
Beim Tausch von Vorführungen kann sich das erste verzögerte Bild
eines Abschnitts ändern. Dann ist die Voraussetzung eigens zu prüfen.
-/
namespace Research.ConfirmationOrder

abbrev Paar := ℤ × ℤ
abbrev Folge := List Paar

def n (p : Folge) : ℤ := p.length
def X (p : Folge) := (p.map Prod.fst).sum
def Z (p : Folge) := (p.map Prod.snd).sum
def P (p : Folge) := (p.map fun r => r.1 * r.2).sum
def C (p : Folge) := n p * P p - X p * Z p
def beitrag (p : Folge) (u : ℤ) := C p * Int.sign (n p * u - X p)

/-- Für jede feste Abfrage u bleibt auch der signierte Beitrag
des Grundkoeffizienten erhalten. Wiederholungen zählen mit. -/
theorem umordnung {p r : Folge} (h : p.Perm r) :
    n p = n r ∧ X p = X r ∧ Z p = Z r ∧ P p = P r ∧
      C p = C r ∧ ∀ u, beitrag p u = beitrag r u := by
  unfold beitrag C n X Z P
  rw [h.length_eq, (h.map Prod.fst).sum_eq, (h.map Prod.snd).sum_eq,
    (h.map fun e => e.1 * e.2).sum_eq]
  simp

def impuls (p : Folge) (e : Paar) : ℤ :=
  if 0 < e.1 ∧ e.2 = 1 ∧ Z p < n p then Int.sign (n p * e.1 - X p) else 0

/-- Spezialfall von H188 für genau zwei Schritte ab leeren Spuren
und q = 0. Der erste Impuls kann nur eine Spur setzen. Bestätigt der
zweite sie, gilt q = 2 und B ist das C nach dem ersten Schritt. -/
def zusatz₂ (vor : Folge) (a b : Paar) : ℤ :=
  let p := vor ++ [a]
  let d := impuls p b
  if d ≠ 0 ∧ impuls vor a = d ∧ Int.sign (C p) = d then 2 * C p else 0

/-- Synthetisches Beispiel. In beiden Reihenfolgen sind beide Impulse
positiv. Allein der gespeicherte Zwischenwert ist verschieden. -/
theorem tausch :
    let vor : Folge := [(0,0)]
    let a : Paar := (2,1)
    let b : Paar := (3,1)
    let p := vor ++ [a,b]
    let r := vor ++ [b,a]
    p.Perm r ∧ (n p, X p, Z p, P p) = (3,5,2,5) ∧ C p = 5 ∧ C r = 5 ∧
      impuls vor a = 1 ∧ impuls (vor ++ [a]) b = 1 ∧
      impuls vor b = 1 ∧ impuls (vor ++ [b]) a = 1 ∧
      zusatz₂ vor a b = 4 ∧ zusatz₂ vor b a = 6 := by
  refine ⟨List.Perm.append_left [(0,0)] (List.Perm.swap (3,1) (2,1) []), ?_⟩
  decide

end Research.ConfirmationOrder
