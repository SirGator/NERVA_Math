import Mathlib

/-!
H254 und H255. Die räumliche Teilung der im Unterricht wechselnden Stellen
ist bereits vorgegeben. Die Breite des zum Teilen nötigen Leerstreifens
und die Reichweite der anschließenden Suche sind verschiedene Größen.
Die Sätze gelten für beliebige vorgegebene Gruppen. Sie betreffen die
binären Vorlagen vor der Weiterleitung an die Motorik.
-/
namespace Research.DisplacementBound

abbrev Ort := ℤ × ℤ
abbrev Gruppe := Set Ort
abbrev Vorlage := Ort → Bool
abbrev Bild := Ort → Option Bool

variable (v : Vorlage) (b : Bild)

/-- Alle ausgewählten Stellen einer Gruppe verwenden denselben Versatz
in derselben Zeile. Außerhalb des Bilds liefert b den Wert none. -/
def passt (g : Gruppe) (d : ℤ) :=
  ∀ p ∈ g, b (p.1 + d, p.2) = some (v p)

def versatz (r : ℕ) (g : Gruppe) : Set ℤ :=
  {d | d.natAbs ≤ r ∧ passt v b g d}

def kandidat (r : ℕ) (teile : Set Gruppe) :=
  ∀ g ∈ teile, (versatz v b r g).Nonempty

section Reichweite

variable {teile : Set Gruppe} {r : ℕ} (weg : Gruppe → ℤ)

/-- Bei einer exakten Kopie pro Gruppe genügt die größte tatsächliche
Verschiebung als Reichweite. Verschiedene Gruppen dürfen wandern oder
an ihrem Platz bleiben. -/
theorem hinreichend (kopie : ∀ g ∈ teile, passt v b g (weg g))
    (nah : ∀ g ∈ teile, (weg g).natAbs ≤ r) : kandidat v b r teile :=
  fun g hg => ⟨weg g,nah g hg,kopie g hg⟩

/-- Nur unter einer Zusatzannahme folgt hier auch die Notwendigkeit.
Es genügt, dass der tatsächliche Ort je Gruppe ein nächster Fundort ist.
Gleich weit entfernte Alternativen sind erlaubt. -/
theorem naechste_kopie (kopie : ∀ g ∈ teile, passt v b g (weg g))
    (minimal : ∀ g ∈ teile, ∀ d, passt v b g d → (weg g).natAbs ≤ d.natAbs) :
    kandidat v b r teile ↔ ∀ g ∈ teile, (weg g).natAbs ≤ r := by
  refine ⟨?_,hinreichend v b weg kopie⟩
  intro h g hg
  obtain ⟨d,hd,hp⟩ := h g hg
  exact (minimal g hg d hp).trans hd

/-- Reine Rechnung für eine angenommene feste Zeichenbreite. -/
theorem beispielbreite (n : ℕ) : ((22 : ℤ) * n).natAbs ≤ 64 ↔ n ≤ 2 := by
  omega

end Reichweite

section Mindestweiten

/-- Sucht man bis R, steht R + 1 für den fehlenden Fundort. -/
noncomputable def weite (R : ℕ) (g : Gruppe) : ℕ :=
  sInf (insert (R + 1) (Int.natAbs '' versatz v b R g))

theorem weite_iff {r R : ℕ} (hr : r ≤ R) (g : Gruppe) :
    weite v b R g ≤ r ↔ (versatz v b r g).Nonempty := by
  let s := insert (R + 1) (Int.natAbs '' versatz v b R g)
  change sInf s ≤ r ↔ _
  constructor
  · intro h
    have hmem : sInf s ∈ s := Nat.sInf_mem ⟨R+1,Set.mem_insert _ _⟩
    rcases Set.mem_insert_iff.mp hmem with he | ⟨d,hd,he⟩
    · omega
    · exact ⟨d,he.symm ▸ h,hd.2⟩
  · rintro ⟨d,hd,hp⟩
    have hmem : d.natAbs ∈ s :=
      Set.mem_insert_of_mem _ ⟨d,⟨hd.trans hr,hp⟩,rfl⟩
    exact (Nat.sInf_le hmem).trans hd

/-- Eine einzige Berechnung bis R genügt für alle kleineren Radien.
Entscheidend ist das Maximum der Mindestweiten aller Gruppen. -/
theorem maximum_iff {r R : ℕ} (hr : r ≤ R) (teile : Finset Gruppe) :
    teile.sup (weite v b R) ≤ r ↔ kandidat v b r teile := by
  simp only [Finset.sup_le_iff,weite_iff v b hr,kandidat,Finset.mem_coe]

end Mindestweiten

section Bindung

variable (r : ℕ) (a c : Gruppe) (rest : Set Gruppe)

theorem vereinigung : versatz v b r (a ∪ c) = versatz v b r a ∩ versatz v b r c := by
  ext d
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨⟨h,fun p ha => hp p (.inl ha)⟩,⟨h,fun p hc => hp p (.inr hc)⟩⟩
  · rintro ⟨⟨h,ha⟩,_,hc⟩
    exact ⟨h,fun p hp => Or.elim hp (ha p) (hc p)⟩

/-- Bei unverändertem Rest kann die Bindung keinen neuen Treffer
erzeugen. Sie verlangt zusätzlich eine gemeinsame Verschiebung. -/
theorem bindung :
    kandidat v b r (insert (a ∪ c) rest) ↔
      kandidat v b r (insert a (insert c rest)) ∧
      ¬ Disjoint (versatz v b r a) (versatz v b r c) := by
  simp only [kandidat,Set.forall_mem_insert,vereinigung,
    Set.not_disjoint_iff_nonempty_inter]
  constructor
  · rintro ⟨⟨d,ha,hc⟩,hr⟩
    exact ⟨⟨⟨d,ha⟩,⟨d,hc⟩,hr⟩,d,ha,hc⟩
  · rintro ⟨⟨_,_,hr⟩,hi⟩
    exact ⟨hi,hr⟩

/-- Waren beide Vorlagen getrennt erfolgreich, so bleibt genau die
gewünschte von diesen beiden übrig, wenn ihre Versatzmengen einander
schneiden und die des Konkurrenten disjunkt sind. Ein Vergleich bloß
der beiden nächstgelegenen Fundorte reicht dafür nicht aus. -/
theorem trennung (w : Vorlage)
    (hv : kandidat v b r (insert a (insert c rest)))
    (hw : kandidat w b r (insert a (insert c rest))) :
    (kandidat v b r (insert (a ∪ c) rest) ∧ ¬ kandidat w b r (insert (a ∪ c) rest)) ↔
    (¬ Disjoint (versatz v b r a) (versatz v b r c) ∧
      Disjoint (versatz w b r a) (versatz w b r c)) := by
  rw [bindung v b,bindung w b]
  simp [hv,hw]

end Bindung

namespace Wiederholung

/-!
Eine endliche Zeile beginnt und endet mit 01. Für beliebiges r liegt
die letzte Kopie außerhalb der Suchweite und die erste an Stelle null.
Beide passen exakt. Der optische Vergleich verrät nicht, welche von
beiden Kopien durch eine Verschiebung entstanden ist.
-/

def paar : Gruppe := {(0,0),(1,0)}
def folge (p : Ort) := decide (p.1 % 2 = 1)
def ende (r : ℕ) := 2 * (r : ℤ) + 2
def zeile (r : ℕ) (p : Ort) : Option Bool :=
  if 0 ≤ p.1 ∧ p.1 ≤ ende r + 1 ∧ p.2 = 0 then some (folge p) else none

theorem fern_und_nah (r : ℕ) :
    r < (ende r).natAbs ∧ passt folge (zeile r) paar (ende r) ∧
      kandidat folge (zeile r) r {paar} := by
  refine ⟨by unfold ende; omega,?_,?_⟩
  · have h : (1 + (2 * (r : ℤ) + 2)) % 2 = 1 := by omega
    simp [passt,paar,zeile,ende,folge,h]
    omega
  · intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    refine ⟨0,by simp,?_⟩
    simp [passt,paar,zeile,ende,folge]
    omega

end Wiederholung
end Research.DisplacementBound
