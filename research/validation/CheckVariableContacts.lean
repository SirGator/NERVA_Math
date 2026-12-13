import Mathlib

/-!
H248. Die Rezeptoren liefern an jeder Stelle einen binären Wert.
X ordnet jedem Unterrichtszeitpunkt das Bild vor der optischen
Wirkung zu. Die Maske wird aus allen diesen Bildern bestimmt und
für die nachfolgende Prüfung festgehalten. Der Vergleich prüft
sowohl vorhandene als auch abwesende Merkmale an jeder ausgewählten
Stelle. Die Anzahl der Rezeptoren muss dabei nicht bekannt sein.
-/
namespace Research.VariableContacts

abbrev Bild (I : Type) := I → Bool

variable {T I K : Type} (X : T → Bild I)

def wechsel (i : I) := ∃ r s, X r i ≠ X s i

def passt (u v : Bild I) := ∀ i, wechsel X i → u i = v i

/-- Jede Ungleichheit zweier Unterrichtsbilder liefert selbst einen
Zeugen für eine wechselnde Stelle. -/
theorem unterricht (r s : T) : passt X (X r) (X s) ↔ X r = X s := by
  constructor
  · intro h
    funext i
    by_contra hn
    exact hn (h i ⟨r,s,hn⟩)
  · intro h i _
    exact congrFun h i

/-- Auch bei einer neuen Eingabe können zwei passende Vorbilder
nur Wiederholungen desselben vollständigen Unterrichtsbildes sein. -/
theorem vorbild (u : Bild I) (r s : T)
    (hr : passt X u (X r)) (hs : passt X u (X s)) : X r = X s :=
  (unterricht X r s).mp fun i hi => (hr i hi).symm.trans (hs i hi)

theorem nur_konstant (u v : Bild I) :
    passt X u v ↔ ∀ i, u i ≠ v i → ∀ r s, X r i = X s i := by
  constructor
  · intro h i hi r s
    by_contra hn
    exact hi (h i ⟨r,s,hn⟩)
  · rintro h i ⟨r,s,hn⟩
    by_contra hi
    exact hn (h i hi r s)

theorem gleiches_muster (u v : Bild I) (h : passt X u v) (w : Bild I) :
    passt X u w ↔ passt X v w :=
  ⟨fun a i hi => (h i hi).symm.trans (a i hi),fun a i hi => (h i hi).trans (a i hi)⟩

section Bestaetigung

variable [Fintype T] (nach : T → K → Prop)

/-- Ein Index ist ein Beobachtungszeitpunkt. Die gleiche Bildvorlage
darf daher mehrfach zählen. Ein optischer Ausgang y wird pro Zeitpunkt
höchstens einmal gezählt. Andere Ausgänge haben eigene Zähler. -/
noncomputable def zaehler (u : Bild I) (y : K) : ℕ := by
  classical
  exact min 2 (Finset.univ.filter fun r => passt X u (X r) ∧ nach r y).card

noncomputable def ungekürzt (u : Bild I) (y : K) : ℕ := by
  classical
  exact min 2 (Finset.univ.filter fun r => u = X r ∧ nach r y).card

theorem vollbild (s : T) (y : K) :
    zaehler X nach (X s) y = ungekürzt X nach (X s) y := by
  classical
  simp [zaehler,ungekürzt,unterricht]

theorem unveraendert (u v : Bild I) (h : passt X u v) (y : K) :
    zaehler X nach u y = zaehler X nach v y := by
  classical
  simp only [zaehler,gleiches_muster X u v h]

/-- Zwei verschiedene Zeitpunkte mit demselben passenden Vorbild
und demselben optischen Nachfolger sind notwendig und hinreichend.
Sie müssen nicht unmittelbar aufeinander folgen. -/
theorem bestaetigt (u : Bild I) (y : K) :
    zaehler X nach u y = 2 ↔
      ∃ r s, r ≠ s ∧ X r = X s ∧ passt X u (X r) ∧ nach r y ∧ nach s y := by
  classical
  unfold zaehler
  rw [min_eq_left_iff]
  change 1 < _ ↔ _
  rw [Finset.one_lt_card_iff]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨r,s,⟨hr,ar⟩,⟨hs,as_⟩,hne⟩
    exact ⟨r,s,hne,vorbild X u r s hr hs,hr,ar,as_⟩
  · rintro ⟨r,s,hne,eq,hr,ar,as_⟩
    exact ⟨r,s,⟨hr,ar⟩,⟨eq ▸ hr,as_⟩,hne⟩

end Bestaetigung

section Grenze

/-- Die erste Stelle wechselt, die zweite bleibt im Unterricht
stets falsch. Jedes Bild wird zweimal mit der jeweils gleichen
optischen Antwort beobachtet. Die Sollregel im Beispiel ist
exklusives Oder. -/
def bilder (r : Bool × Bool) : Bild Bool := fun i => if i then r.1 else false
def folge (r : Bool × Bool) (y : Bool) := r.1 = y
def soll (u : Bild Bool) := u true ^^ u false
def neu : Bild Bool := fun i => !i

theorem gegenbeispiel :
    (∀ r y, folge r y ↔ soll (bilder r) = y) ∧
    (∀ r, neu ≠ bilder r) ∧ soll neu = true ∧
    zaehler bilder folge neu false = 2 ∧ zaehler bilder folge neu true ≠ 2 := by
  refine ⟨by simp [folge,soll,bilder],?_,rfl,?_,?_⟩
  · intro r h
    simpa [neu,bilder] using congrFun h false
  · apply (bestaetigt _ _ _ _).mpr
    refine ⟨(false,false),(false,true),by decide,rfl,?_,rfl,rfl⟩
    rintro i ⟨r,s,hn⟩
    cases i
    · exact (hn rfl).elim
    · rfl
  · intro h
    obtain ⟨r,_,_,_,hr,hy,_⟩ := (bestaetigt _ _ _ _).mp h
    have hw : wechsel bilder true := ⟨(false,false),(true,false),by decide⟩
    exact Bool.false_ne_true ((hr true hw).trans hy)

end Grenze
end Research.VariableContacts
