import Mathlib

/-!
H260 bis H262. Vier Gruppen aus einer bereits geteilten Maske.
Die Erweiterung um zwei Spalten geschieht vor der gemeinsamen
horizontalen Verschiebung aller Stellen einer Gruppe. Ein Treffer
darf kein ausgewähltes Pixel über den Bildrand schieben.
Die Vereinigung aller bestätigten Vorschläge verwirft die Fundorte.
Die Sätze betreffen ausschließlich diesen Weg.
-/
namespace Research.NeighbourRoles

abbrev Ort := ℤ × ℤ
abbrev Gruppe := Fin 4
abbrev Maske := Gruppe → Set Ort
abbrev Bild := Ort → Bool

variable {T A : Type} (w : ℤ) (m : Maske)

def umfeld (g : Gruppe) : Set Ort :=
  {p | 0 ≤ p.1 ∧ p.1 < w ∧
    ∃ q ∈ m g, p.2 = q.2 ∧ (p.1 - q.1).natAbs ≤ 2}

def stelle (p : Ort) (d : ℤ) : Ort := (p.1+d,p.2)

def passt (v b : Bild) (g : Gruppe) (d : ℤ) :=
  d.natAbs ≤ 64 ∧ ∀ p ∈ umfeld w m g,
    0 ≤ p.1+d ∧ p.1+d < w ∧ b (stelle p d) = v p

def trifft (v b : Bild) := ∀ g, ∃ d, passt w m v b g d

def vorschlag (v : T → Bild) (kontakt : T → A → Prop) (b : Bild) : Set A :=
  {y | ∃ t, trifft w m (v t) b ∧ kontakt t y}

theorem kern {g : Gruppe} {p : Ort} (hp : p ∈ m g) (links : 0 ≤ p.1) (rechts : p.1 < w) :
    p ∈ umfeld w m g :=
  ⟨links,rechts,p,hp,rfl,by simp⟩

section Ortsverlust

/-- Die passenden Stellen dürfen wechseln. Wenn jeder vollständige
Gruppentreffer in beiden Richtungen irgendwo erhalten bleibt, bleibt
die gesamte Vorschlagsmenge gleich, auch bei Mehrfachbestätigungen. -/
theorem gleiche_praesenz (v : T → Bild) (kontakt : T → A → Prop) (b c : Bild)
    (h : ∀ t g, (∃ d, passt w m (v t) b g d) ↔ (∃ d, passt w m (v t) c g d)) :
    vorschlag w m v kontakt b = vorschlag w m v kontakt c := by
  have hit (t : T) : trifft w m (v t) b ↔ trifft w m (v t) c :=
    forall_congr' (h t)
  ext y
  simp only [vorschlag,Set.mem_ofPred_eq,hit]

/-- Zwei konkurrierende Vorlagen genügen für Mehrdeutigkeit. Andere
Vorlagen dürfen zusätzlich treffen. -/
theorem beide (v : T → Bild) (kontakt : T → A → Prop) (b : Bild)
    {i j : T} {x y : A} (hi : trifft w m (v i) b) (hj : trifft w m (v j) b)
    (hx : kontakt i x) (hy : kontakt j y) (hne : x ≠ y) :
    (vorschlag w m v kontakt b).Nontrivial :=
  ⟨x,⟨i,hi,hx⟩,y,⟨j,hj,hy⟩,hne⟩

end Ortsverlust

section Kontext

/-- K liegt in derselben Gruppe wie das zu unterscheidende Zeichen.
Alle Vorlagen haben dort dieselben Werte. Passt dieser gemeinsame
Kontext an genau einer möglichen Lage, muss auch das Zeichen dort
passen. Die übrigen Gruppen behalten ihre freie Wahl der Lage. -/
theorem verankert (v : T → Bild) (b : Bild) (i : T) (g : Gruppe)
    (K : Set Ort) (hk : K ⊆ umfeld w m g)
    (gleich : ∀ t p, p ∈ K → v t p = v i p) (d : ℤ)
    (eindeutig : ∀ e : ℤ, e.natAbs ≤ 64 →
      (∀ p ∈ K, 0 ≤ p.1+e ∧ p.1+e < w ∧ b (stelle p e) = v i p) → e = d)
    (t : T) :
    trifft w m (v t) b ↔
      passt w m (v t) b g d ∧ ∀ h, h ≠ g → ∃ e, passt w m (v t) b h e := by
  constructor
  · intro ht
    obtain ⟨e,he,hp⟩ := ht g
    have ed : e = d := by
      apply eindeutig e he
      intro p pk
      rw [← gleich t p pk]
      exact hp p (hk pk)
    exact ⟨ed ▸ And.intro he hp,fun h _ => ht h⟩
  · rintro ⟨hg,hr⟩ h
    by_cases h' : h = g
    · exact ⟨d,h' ▸ hg⟩
    · exact hr h h'

/-- Gleiche Kontextstellen und eine eindeutige Lage genügen zusammen
mit mindestens einem trennenden Pixel je Konkurrenten. Der Treffer
der gesuchten Vorlage in allen vier Gruppen ist vorausgesetzt. -/
theorem nur_ziel (v : T → Bild) (kontakt : T → A → Prop) (b : Bild) (i : T)
    (g : Gruppe) (K : Set Ort) (hk : K ⊆ umfeld w m g)
    (gleich : ∀ t p, p ∈ K → v t p = v i p) (d : ℤ)
    (eindeutig : ∀ e : ℤ, e.natAbs ≤ 64 →
      (∀ p ∈ K, 0 ≤ p.1+e ∧ p.1+e < w ∧ b (stelle p e) = v i p) → e = d)
    (anders : ∀ t, t ≠ i → ∃ p ∈ umfeld w m g, v t p ≠ v i p)
    (hi : trifft w m (v i) b) :
    vorschlag w m v kontakt b = {y | kontakt i y} := by
  have fixiert (t : T) (h : trifft w m (v t) b) :=
    ((verankert w m v b i g K hk gleich d eindeutig t).mp h).1
  ext y
  constructor
  · rintro ⟨t,ht,hy⟩
    by_cases h : t = i
    · exact h ▸ hy
    obtain ⟨p,hp,neq⟩ := anders t h
    exact (neq (((fixiert t ht).2 p hp).2.2.symm.trans ((fixiert i hi).2 p hp).2.2)).elim
  · exact fun hy => ⟨i,hi,hy⟩

end Kontext

namespace Tausch

/-!
Konstruiertes Bild mit zehn Spalten. In den Zeilen 0, 40, 80 und 120
wechselt je eine Vorlagenstelle bei x = 2. Die Erweiterung prüft die
Spalten 0 bis 4. In jeder dieser vier Zeilen im Testbild stehen die
Muster 00000 und 00100 nebeneinander. Nur in der ersten Zeile werden
sie vertauscht. Die vier Nachbarpixel sehen in beiden Lagen gleich aus.
-/

def gruppen (g : Gruppe) : Set Ort := {(2,40 * (g.val : ℤ))}
def vorlage (x : Bool) (p : Ort) :=
  if p.2 % 40 = 0 ∧ p.1 = 2 then x else false
def bild (rechts : Bool) (p : Ort) :=
  let wert := if p.2 = 0 then rechts else true
  if p.2 % 40 = 0 then (if p.1 = 2 then !wert else if p.1 = 7 then wert else false)
  else false

theorem findet (x rechts : Bool) : trifft 10 gruppen (vorlage x) (bild rechts) := by
  intro g
  let wert := if g.val = 0 then rechts else true
  let d : ℤ := if x = wert then 5 else 0
  refine ⟨d,by unfold d; split <;> decide,?_⟩
  rintro p ⟨_,_,q,hq,hy,hx⟩
  have eq : q = (2,40 * (g.val : ℤ)) := Set.mem_singleton_iff.mp hq
  subst q
  change p.2 = 40 * (g.val : ℤ) at hy
  change (p.1 - 2).natAbs ≤ 2 at hx
  have gr : 0 ≤ p.1 ∧ p.1 < 5 := by omega
  have h0 : p.2 = 0 ↔ g.val = 0 := by omega
  have h40 : p.2 % 40 = 0 := by omega
  simp only [bild,vorlage,stelle,h0,h40,ite_true,true_and]
  change 0 ≤ p.1 + d ∧ p.1 + d < 10 ∧
    (if p.1 + d = 2 then !wert else if p.1 + d = 7 then wert else false) =
    (if p.1 = 2 then x else false)
  unfold d
  cases x <;> cases wert <;> simp <;> grind

theorem beide_ausgaenge (rechts : Bool) :
    vorschlag 10 gruppen vorlage Eq (bild rechts) = Set.univ := by
  ext x
  exact iff_of_true ⟨x,findet x rechts,rfl⟩ (Set.mem_univ _)

theorem keine_auswahl (lesen : Set Bool → Bool) :
    ¬ ∀ rechts, lesen (vorschlag 10 gruppen vorlage Eq (bild rechts)) = rechts := by
  intro h
  have a := h false
  have b := h true
  rw [beide_ausgaenge] at a b
  exact Bool.false_ne_true (a.symm.trans b)

end Tausch
end Research.NeighbourRoles
