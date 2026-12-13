import Mathlib

/-!
H253. Eine Ortsgruppe prüft alle ausgewählten Pixel einer binären
Vorlage mit demselben horizontalen Versatz. Eine fehlende Bildstelle
außerhalb der Fläche weist den Vergleich ab. Die möglichen Versätze
dürfen je Gruppe verschieden sein. Alle Gruppen prüfen denselben
Vorlagenindex. Das Modell beschreibt den Vergleich vor einer etwaigen
Weiterleitung an andere Zellen.
-/
namespace Research.LocalDisplacement

abbrev Ort := ℤ × ℤ
abbrev Bild := Ort → Option Bool

section Vergleich

variable {T G : Type} (vorlage : T → Ort → Bool) (gruppe : G → Set Ort)
    (erlaubt : G → ℤ → Prop) (bild : Bild)

def passt (i : T) (g : G) (d : ℤ) :=
  ∀ p ∈ gruppe g, bild (p.1 + d, p.2) = some (vorlage i p)

def gemeinsam (i : T) :=
  ∃ d, ∀ g, erlaubt g d ∧ passt vorlage gruppe bild i g d

def kandidat (i : T) :=
  ∀ g, ∃ d, erlaubt g d ∧ passt vorlage gruppe bild i g d

theorem gemeinsam_lokal {i : T} (h : gemeinsam vorlage gruppe erlaubt bild i) :
    kandidat vorlage gruppe erlaubt bild i := by
  obtain ⟨d,hd⟩ := h
  exact fun g => ⟨d,hd g⟩

/-- Bei einem größeren Suchbereich kann eine bisherige Mehrdeutigkeit
allein durch diese Änderung nicht verschwinden. -/
theorem erweiterung {mehr : G → ℤ → Prop} (h : ∀ g d, erlaubt g d → mehr g d)
    {i : T} (hi : kandidat vorlage gruppe erlaubt bild i) :
    kandidat vorlage gruppe mehr bild i := by
  intro g
  obtain ⟨d,hd,hp⟩ := hi g
  exact ⟨d,h g d hd,hp⟩

/-- In der ablehnenden Gruppe darf das widersprechende Pixel vom
Versatz abhängen. Ein einzelnes für alle Versätze ungeeignetes Pixel
ist dazu nicht erforderlich. -/
theorem ablehnung (i : T) :
    ¬ kandidat vorlage gruppe erlaubt bild i ↔
      ∃ g, ∀ d, erlaubt g d → ∃ p ∈ gruppe g,
        bild (p.1 + d, p.2) ≠ some (vorlage i p) := by
  unfold kandidat passt
  push Not
  rfl

theorem eindeutig {i : T} (hi : kandidat vorlage gruppe erlaubt bild i) :
    (∀ j, kandidat vorlage gruppe erlaubt bild j ↔ j = i) ↔
      ∀ j, j ≠ i → ∃ g, ∀ d, erlaubt g d → ∃ p ∈ gruppe g,
        bild (p.1 + d, p.2) ≠ some (vorlage j p) := by
  constructor
  · intro h j hj
    exact (ablehnung vorlage gruppe erlaubt bild j).mp fun hp => hj ((h j).mp hp)
  · intro h j
    refine ⟨fun hp => ?_,fun e => e.symm ▸ hi⟩
    by_contra hn
    exact (ablehnung vorlage gruppe erlaubt bild j).mpr (h j hn) hp

end Vergleich

namespace Tausch

/-!
Konstruiertes Beispiel auf einer einzigen Bildzeile. Die beiden
getrennten Gruppen lesen links 01 und rechts 10. Die Vorlage false
gibt diese Belegung wieder, true vertauscht die beiden Rollen.
Die beiden Teilmuster haben auch nach dem Tausch disjunkte Fundorte.
-/

def stellen (g : Bool) : Set Ort :=
  if g then {(2,0),(3,0)} else {(0,0),(1,0)}

def muster (i : Bool) (p : Ort) : Bool :=
  i ^^ decide (p.1 = 1 ∨ p.1 = 2)

def zeile (p : Ort) : Option Bool :=
  if 0 ≤ p.1 ∧ p.1 < 4 ∧ p.2 = 0 then some (muster false p) else none

def frei (_ : Bool) (_ : ℤ) := True
def radius (r : ℕ) (_ : Bool) (d : ℤ) := -(r : ℤ) ≤ d ∧ d ≤ (r : ℤ)

theorem original : gemeinsam muster stellen frei zeile false := by
  refine ⟨0,fun g => ⟨trivial,?_⟩⟩
  cases g <;> simp [passt,stellen,zeile]

theorem tausch_links {d : ℤ} (h : passt muster stellen zeile true false d) :
    d = 2 := by
  have a := h (0,0) (by simp [stellen])
  have b := h (1,0) (by simp [stellen])
  simp [zeile,muster] at a b
  omega

theorem kein_gemeinsamer_tausch : ¬ gemeinsam muster stellen frei zeile true := by
  rintro ⟨d,h⟩
  have e := tausch_links (h false).2
  subst d
  have h₃ := (h true).2 (3,0) (by simp [stellen])
  simp [zeile] at h₃

/-- Schon ein Radius von zwei reicht, um beide Rollen zu verwechseln.
Bei kleineren Radien bleibt nur die richtige Vorlage. -/
theorem grenze (r : ℕ) :
    kandidat muster stellen (radius r) zeile false ∧
    (kandidat muster stellen (radius r) zeile true ↔ 2 ≤ r) := by
  constructor
  · intro g
    refine ⟨0,by simp [radius],?_⟩
    cases g <;> simp [passt,stellen,zeile]
  · constructor
    · intro h
      obtain ⟨d,hd,hp⟩ := h false
      have e := tausch_links hp
      unfold radius at hd
      omega
    · intro hr g
      cases g
      · exact ⟨2,by unfold radius; omega,by simp [passt,stellen,zeile,muster]⟩
      · exact ⟨-2,by unfold radius; omega,by simp [passt,stellen,zeile,muster]⟩

theorem mehrdeutig :
    kandidat muster stellen frei zeile false ∧
    kandidat muster stellen frei zeile true ∧
    ¬ gemeinsam muster stellen frei zeile true :=
  ⟨gemeinsam_lokal _ _ _ _ original,
   erweiterung _ _ (radius 2) _ (fun _ _ _ => trivial) ((grenze 2).2.mpr le_rfl),
   kein_gemeinsamer_tausch⟩

end Tausch
end Research.LocalDisplacement
