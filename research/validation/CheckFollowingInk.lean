import Mathlib

/-!
H267 bis H269. Hier wird eine nach rechts erweiterte Gruppe betrachtet.
Die Gegenrichtung erhält man durch Spiegeln der horizontalen Koordinate.
Ein Ort besteht aus Spalte und Zeile. Die variablen Bildstellen einer
Gruppe bilden die Menge m. Links bleibt der Grundrand 2 bestehen, rechts
kommt der positive Unterschied der kalibrierten Reichweiten hinzu.

Die bisher möglichen Verschiebungen enthalten bereits den Grundvergleich
einschließlich der Grenzen der Verschiebung. F bezeichnet je Lage die
nicht übereinstimmenden oder nach Verschiebung außerhalb des Bildes
liegenden Punkte in Vorlagenkoordinaten. Es werden weder Messwerte noch
die Entscheidungen des vollständigen Netzes vorausgesetzt.
-/
namespace Research.FollowingInk

abbrev Ort := ℕ × ℕ

def rand (l r : ℕ) := 2 + (r-l)

def rechts (w : ℕ) (m : Set Ort) (k : ℕ) : Set Ort :=
  {p | p.1 < w ∧ ∃ q ∈ m, p.2 = q.2 ∧ q.1 + 2 < p.1 ∧ p.1 ≤ q.1 + k}

def bleibt (w : ℕ) (m : Set Ort) (D : Set ℤ) (F : ℤ → Set Ort) (k : ℕ) :=
  ∃ d ∈ D, Disjoint (rechts w m k) (F d)

variable {w k l r : ℕ} {m : Set Ort}

/-- Für jede bisher mögliche Lage muss mindestens eine neue Stelle
abweichen. Der ausschlaggebende Punkt darf je Lage verschieden sein. -/
theorem ausgeschlossen (D : Set ℤ) (F : ℤ → Set Ort) :
    ¬ bleibt w m D F k ↔
    ∀ d ∈ D, ∃ p ∈ F d, p.1 < w ∧
      ∃ q ∈ m, p.2 = q.2 ∧ q.1 + 2 < p.1 ∧ p.1 ≤ q.1 + k := by
  constructor
  · intro hn d hd
    have h : ¬ Disjoint (rechts w m k) (F d) := fun h => hn ⟨d,hd,h⟩
    obtain ⟨p,hp,hf⟩ := Set.not_disjoint_iff.mp h
    exact ⟨p,hf,hp⟩
  · rintro h ⟨d,hd,hf⟩
    obtain ⟨p,hp,hm⟩ := h d hd
    exact Set.disjoint_left.mp hf hm hp

/-- Reiner Leerraum in der Vorlage, unveränderte übrige Stellen und
gültige Bildgrenzen vorausgesetzt. G gibt die gesetzten Punkte des
Nachbarzeichens relativ zu dessen Anfang an. Nur dieselbe Zeile zählt.
Ein früher Punkt in einer anderen Zeile kann wirkungslos bleiben. -/
def tinte (s : ℕ) (G : Set Ort) : Set Ort :=
  (fun p => (s+p.1,p.2)) '' G

theorem nachbar {s : ℕ} {G : Set Ort} :
    ¬ Disjoint (rechts w m (rand l r)) (tinte s G) ↔
      ∃ p ∈ G, s+p.1 < w ∧ ∃ q ∈ m,
        p.2 = q.2 ∧ q.1+2 < s+p.1 ∧ s+p.1 ≤ q.1+2+(r-l) := by
  rw [Set.not_disjoint_iff]
  constructor
  · rintro ⟨_,⟨hw,q,hq,hy,hx,hk⟩,p,hp,rfl⟩
    exact ⟨p,hp,hw,q,hq,hy,hx,by simpa [rand, Nat.add_assoc] using hk⟩
  · rintro ⟨p,hp,hw,q,hq,hy,hx,hk⟩
    exact ⟨(s+p.1,p.2),⟨hw,q,hq,hy,hx,by simpa [rand, Nat.add_assoc] using hk⟩,p,hp,rfl⟩

/-- Wenn die Gruppe jemals vollständig ausfällt, existiert eine
eindeutige erste Ausfallbreite. Schon der Grundvergleich kann scheitern.
Liegt keine erreichbare Störung vor, kann die Gruppe immer passen. -/
theorem erste_stoerung (D : Set ℤ) (F : ℤ → Set Ort)
    (h : ∃ t, ¬ bleibt w m D F (2+t)) :
    ∃! a, ∀ t, bleibt w m D F (2+t) ↔ t < a := by
  classical
  have eqv (t : ℕ) : bleibt w m D F (2+t) ↔ t < Nat.find h := by
    constructor
    · rintro ⟨d,hd,hf⟩
      by_contra! hle
      apply Nat.find_spec h
      refine ⟨d,hd,Disjoint.mono_left ?_ hf⟩
      rintro p ⟨hw,q,hq,hy,hx,hk⟩
      exact ⟨hw,q,hq,hy,hx,by omega⟩
    · exact fun lt => not_not.mp (Nat.find_min h lt)
  refine ⟨Nat.find h,eqv,?_⟩
  intro b hb
  have u := (hb b).symm.trans (eqv b)
  have v := (hb (Nat.find h)).symm.trans (eqv (Nat.find h))
  omega

/-- Für zwei Vorlagen ist eine trennende Breite genau dann möglich,
wenn die nächste störende Abweichung beim Konkurrenten früher eintritt.
Die Annahme benennt jeweils die erste Breite, bei der auch die letzte
passende Lage ausfällt. Andere Gruppen sind fest und bereits erfüllt. -/
theorem trennbereich {D E : Set ℤ} {F H : ℤ → Set Ort} {a b : ℕ}
    (ziel : ∀ t, bleibt w m D F (2+t) ↔ t < a)
    (fremd : ∀ t, bleibt w m E H (2+t) ↔ t < b) :
    ((bleibt w m D F (rand l r) ∧ ¬ bleibt w m E H (rand l r)) ↔
      b ≤ r-l ∧ r-l < a) ∧
    ((∃ t, bleibt w m D F (2+t) ∧ ¬ bleibt w m E H (2+t)) ↔ b < a) := by
  simp only [rand, ziel, fremd, not_lt]
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨t,ht,hu⟩
    omega
  · exact fun h => ⟨b,h,le_rfl⟩

section Beispiel

/-!
Konstruiertes Gegenbeispiel. Die einzige variable Stelle liegt in
Spalte null, Zeile null. Die bisher passende Lage ist null. Der
Nachbar hat einen einzigen abweichenden Punkt im sichtbaren Bereich.
Ein solcher Punkt kann auch aus der nächsten Textspalte stammen.
-/

def punkt (s y : ℕ) := tinte s {(0,y)}

theorem punktregel {s y : ℕ} (sichtbar : s < w) (hinter : 2 < s) :
    bleibt w {(0,0)} {0} (fun _ => punkt s y) k ↔ y ≠ 0 ∨ k < s := by
  rw [← not_iff_not, ausgeschlossen]
  simp [punkt, tinte, sichtbar, hinter]

/-- Für jeden positiven Zusatz kann dieselbe Konkurrenz von einem
Treffer zu einem Ausfall wechseln und durch eine Spalte Abstand oder
eine andere Nachbarform wieder zurück. Das eigentliche Zeichen bleibt
unverändert. -/
theorem umkehr (zuwachs : 2 < k) (platz : k+1 < w) :
    bleibt w {(0,0)} {0} (fun _ => punkt k 0) 2 ∧
    ¬ bleibt w {(0,0)} {0} (fun _ => punkt k 0) k ∧
    bleibt w {(0,0)} {0} (fun _ => punkt (k+1) 0) k ∧
    bleibt w {(0,0)} {0} (fun _ => punkt k 1) k := by
  have hw : k < w := by omega
  have hk : 2 < k+1 := by omega
  simp [punktregel hw zuwachs, punktregel platz hk, zuwachs]

/-- Die ursprüngliche Eindeutigkeit kann sich sogar umkehren,
wenn eine andere Spalte beim richtigen Zeichen näher heranrückt
und zugleich ein entfernterer Nachbar das falsche Zeichen freigibt. -/
theorem naehe {s t : ℕ} (h : 2 < s) (a : s ≤ k) (b : k < t) (c : t < w) :
    ¬ bleibt w {(0,0)} {0} (fun _ => punkt s 0) k ∧
    bleibt w {(0,0)} {0} (fun _ => punkt t 0) k := by
  have hs : s < w := by omega
  have ht : 2 < t := by omega
  simp [punktregel hs h, punktregel c ht, a,b]

end Beispiel
end Research.FollowingInk
