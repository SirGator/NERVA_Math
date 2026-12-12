import Mathlib

/-!
H152 und H153. Ein Feld enthält die neun Dunkelheitsbits um einen
Ankerpunkt. Ein Code zählt überall gleich, unabhängig vom Ort. Eine
Verschiebung oder ein Tausch muss die vollständigen überlappenden
Felder einschließlich der Ränder umordnen. Eine bloße Permutation der
Einzelpixel genügt dafür im Allgemeinen nicht. Ob die Voraussetzung
auf einer Aufnahme erfüllt ist, bleibt gesondert zu prüfen.
-/
namespace Research.PooledPattern
open Equiv
open scoped Classical

abbrev Feld := Fin 3 → Fin 3 → Bool
abbrev Code := Fin 512

variable {P : Type} [Fintype P]

def anzahl (kodieren : Feld → Code) (X : P → Feld) (c : Code) :=
  ∑ p, if kodieren (X p) = c then (1 : ℕ) else 0

/-- Jede Bijektion der Anker erhält die Zahl der Felder je Code. -/
theorem histogramm (kodieren : Feld → Code) (X Y : P → Feld)
    (e : Perm P) (transport : ∀ p, Y p = X (e p)) :
    anzahl kodieren Y = anzahl kodieren X := by
  funext c
  simp only [anzahl, transport]
  exact Equiv.sum_comp e fun p => if kodieren (X p) = c then (1 : ℕ) else 0

/-- Die Bijektion kann sich auf eine Teilmenge beschränken, wenn
außerhalb alle Felder unverändert bleiben. -/
theorem teilbild (kodieren : Feld → Code) (X Y : P → Feld)
    (s : Set P) (e : Perm s)
    (innen : ∀ p : s, Y p = X (e p)) (aussen : ∀ p ∉ s, Y p = X p) :
    anzahl kodieren Y = anzahl kodieren X := by
  apply histogramm kodieren X Y (Equiv.Perm.ofSubtype e)
  intro p
  by_cases hp : p ∈ s
  · rw [Equiv.Perm.ofSubtype_apply_of_mem e hp]
    exact innen ⟨p,hp⟩
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem e hp]
    exact aussen p hp

/-- Der gleiche synaptische Zustand w und dieselbe Quantisierung q
ergeben denselben lokalen Strom. q darf sämtliche Häufigkeiten gemeinsam
verarbeiten. Andere Rezeptoren oder spätere Motoren sind nicht erfasst. -/
def strom (kodieren : Feld → Code) (q : (Code → ℕ) → Code → ℤ)
    (w : Code → ℤ) (X : P → Feld) :=
  ∑ c, w c * q (anzahl kodieren X) c

theorem gleicher_strom (kodieren : Feld → Code) (q : (Code → ℕ) → Code → ℤ)
    (w : Code → ℤ) (X Y : P → Feld) (gleich : anzahl kodieren X = anzahl kodieren Y) :
    strom kodieren q w X = strom kodieren q w Y := by
  rw [strom, strom, gleich]

section Tausch
variable {I R : Type} [Fintype I] [Fintype R]

/-- Zwei getrennte gleich große Gruppen von Feldern. I beschreibt
den lokalen Ort innerhalb jeder Gruppe. R ist der gemeinsame Rest.
Eine leere Gruppe als Gegenstück modelliert eine Verschiebung. -/
def paar (A B : I → Feld) (rest : R → Feld) : (I ⊕ I) ⊕ R → Feld :=
  Sum.elim (Sum.elim A B) rest

theorem tausch (kodieren : Feld → Code) (A B : I → Feld) (rest : R → Feld) :
    anzahl kodieren (paar B A rest) = anzahl kodieren (paar A B rest) := by
  apply histogramm _ _ _ (Equiv.sumCongr (Equiv.sumComm I I) (Equiv.refl R))
  rintro ((i|i)|r) <;> rfl

/-- Fordert die Zeichenreihenfolge zwei verschiedene Antworten, kann ein
Leser allein aus den Häufigkeiten nicht beide liefern. -/
theorem reihenfolge {Antwort : Type} (kodieren : Feld → Code) (A B : I → Feld)
    (rest : R → Feld) (lesen : (Code → ℕ) → Antwort) (a b : Antwort) (h : a ≠ b) :
    ¬ (lesen (anzahl kodieren (paar A B rest)) = a ∧
       lesen (anzahl kodieren (paar B A rest)) = b) := by
  rw [tausch kodieren A B rest]
  exact fun p => h (p.1.symm.trans p.2)

end Tausch

def linear (w x : P → ℤ) := ∑ p, w p * x p

/-- Ein ortsabhängiger linearer Leser ist für alle Eingaben unter allen
Permutationen genau dann invariant, wenn alle Ortsgewichte gleich sind. -/
theorem ortsgewichte (w : P → ℤ) :
    (∀ (e : Perm P) (x : P → ℤ), linear w (x ∘ e) = linear w x) ↔
      ∀ p q, w p = w q := by
  constructor
  · intro alle p q
    let x := fun i => if i = q then (1 : ℤ) else 0
    have bild : x ∘ swap p q = fun i => if i = p then (1 : ℤ) else 0 := by
      funext i
      have eq : swap p q i = q ↔ i = p := by
        simpa using (swap p q).injective.eq_iff (a := i) (b := p)
      simp [x, eq]
    have h := alle (swap p q) x
    rw [bild] at h
    simpa [linear, x, mul_ite] using h
  · intro alle e x
    calc
      _ = ∑ p, w (e p) * x (e p) := Finset.sum_congr rfl fun p _ =>
        congrArg (fun z => z * x (e p)) (alle p (e p))
      _ = _ := Equiv.sum_comp e fun p => w p * x p

end Research.PooledPattern
