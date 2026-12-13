import Mathlib

/-!
H264. Ein Eintrag beschreibt die letzte lückenlos passende
Entfernung an einer Seite einer Gruppe in einer bestimmten
Lage einer bereits vollständig passenden Vorlage. Die Listen
enthalten sämtliche solchen Lagen, auch bei Mehrdeutigkeit.
Die Ableitung setzt diese beobachteten Grenzen voraus.
-/
namespace Research.LocalMargins

abbrev Seite := Fin 4 × Bool
abbrev Grenzen := Seite → List ℕ
abbrev Breite := Seite → ℕ

def grenze : List ℕ → ℕ
  | [] => 16
  | n :: ns => min n (grenze ns)

theorem grenze_genau (b : ℕ) (ns : List ℕ) :
    b ≤ grenze ns ↔ b ≤ 16 ∧ ∀ n ∈ ns, b ≤ n := by
  induction ns with
  | nil => simp [grenze]
  | cons n rest ih =>
    rw [grenze,le_min_iff,ih]
    simp only [List.forall_mem_cons]
    tauto

def lokal (d : Grenzen) (s : Seite) :=
  if d s = [] then 2 else grenze (d s)

def erhaelt (d : Grenzen) (b : Breite) :=
  ∀ s, b s ≤ 16 ∧ (d s = [] → b s ≤ 2) ∧ ∀ n ∈ d s, b s ≤ n

/-- Die komponentenweise größte zulässige Wahl erhält jede
einzelne Lage. An unbeobachteten Stellen gilt die Ausgangsgrenze. -/
theorem genau (d : Grenzen) (b : Breite) : erhaelt d b ↔ b ≤ lokal d := by
  change _ ↔ ∀ s, b s ≤ lokal d s
  apply forall_congr'
  intro s
  by_cases h : d s = []
  · simp [lokal,h]
    omega
  · simp [lokal,h,grenze_genau]

theorem alle_lagen (d : Grenzen) : erhaelt d (lokal d) :=
  (genau d _).mpr le_rfl

theorem maximal (d : Grenzen) (b : Breite) (h : erhaelt d b) :
    b ≤ lokal d := (genau d b).mp h

theorem kein_verlust_der_ausgangsbreite (d : Grenzen)
    (h : ∀ s, ∀ n ∈ d s, 2 ≤ n) : ∀ s, 2 ≤ lokal d s :=
  (genau d (fun _ => 2)).mp (fun s => ⟨show 2 ≤ 16 by decide,fun _ => le_rfl,h s⟩)

/-- Wird das Archiv erweitert, kann bei bereits gesehenen
Seiten die Breite nur gleich bleiben oder sinken. -/
theorem weitere_beobachtung (d e : Grenzen) (s : Seite)
    (alt : d s ≠ []) (inkl : ∀ n ∈ d s, n ∈ e s) :
    lokal e s ≤ lokal d s := by
  conv_rhs => unfold lokal
  rw [ite_eq_right alt,grenze_genau]
  have h := alle_lagen e s
  exact ⟨h.1,fun n hn => h.2.2 n (inkl n hn)⟩

/-- Schon bei zwei Lagen darf man für linke und rechte
Erweiterung nicht jeweils die günstigere Lage wählen. -/
theorem lagenwechsel :
    let passt := fun (k : Bool) (l r : ℕ) =>
      l ≤ (if k then 16 else 2) ∧ r ≤ (if k then 2 else 16)
    (∃ k, passt k 16 2) ∧ (∃ k, passt k 2 16) ∧ ¬ ∃ k, passt k 16 16 := by
  decide

end Research.LocalMargins
