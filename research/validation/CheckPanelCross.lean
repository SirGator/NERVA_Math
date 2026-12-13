import Mathlib

/-!
H236. Erster freier Blick auf die Aufträge 30 und 31 nach derselben
Pfadausgabe. Jeweils false bezeichnet die Herkunft aus Fall 30,
true die Herkunft aus Fall 31. Die erste Achse wählt den Textbereich,
die zweite die Desktop-Leiste. Die beiden Mischbilder sind externe
Gegenproben. Über die Reaktion in einem fortgesetzten Gastlauf wird
aus diesen vier Schritten allein nichts abgeleitet.
-/
namespace Research.PanelCross
open Finset

abbrev Tabelle (K : Type) := Bool → Bool → K

section Bilder

variable {I X : Type} [DecidableEq I]
variable (text leiste : Finset I) (a b : I → X)

/-- Beide Auswahlbits werden ausschließlich zum Bau des Bildes
benutzt. Die restlichen Bildpunkte stammen immer aus Fall 30. -/
def bild (t p : Bool) (i : I) :=
  if i ∈ text then (if t then b i else a i)
  else if i ∈ leiste then (if p then b i else a i)
  else a i

theorem diagonale (h : ∀ i, i ∉ text ∪ leiste → a i = b i) :
    bild text leiste a b false false = a ∧ bild text leiste a b true true = b := by
  constructor
  · funext i
    simp [bild]
  · funext i
    by_cases ht : i ∈ text
    · simp [bild,ht]
    by_cases hp : i ∈ leiste
    · simp [bild,hp]
    simp [bild,ht,hp,h i (by simp [ht,hp])]

/-- Bei gleicher Leiste unterscheiden sich genau die verschiedenen
Textpixel der beiden Ursprungsbilder. -/
theorem textwechsel (p : Bool) (i : I) :
    bild text leiste a b false p i ≠ bild text leiste a b true p i ↔
      i ∈ text ∧ a i ≠ b i := by
  by_cases h : i ∈ text <;> simp [bild,h]

theorem leistenwechsel (h : Disjoint text leiste) (t : Bool) (i : I) :
    bild text leiste a b t false i ≠ bild text leiste a b t true i ↔
      i ∈ leiste ∧ a i ≠ b i := by
  by_cases hp : i ∈ leiste
  · have ht : i ∉ text := fun hi => disjoint_left.mp h hi hp
    simp [bild,hp,ht]
  · simp [bild,hp]

/-- Das Netz erhält den identischen Startzustand einschließlich
Eigenkopie, Uhren und etwaiger Zufallszustände. Jede Änderung der
Wahl bei festem Text erfordert dann einen Unterschied in der Leiste. -/
theorem notwendiges_pixel {S K : Type} (f : S → (I → X) → S × K) (s : S)
    (h : Disjoint text leiste) (t : Bool)
    (hw : (f s (bild text leiste a b t false)).2 ≠ (f s (bild text leiste a b t true)).2) :
    ∃ i ∈ leiste, a i ≠ b i := by
  by_contra hn
  apply hw
  have eq : bild text leiste a b t false = bild text leiste a b t true := by
    funext i
    by_contra hi
    have := (leistenwechsel text leiste a b h t i).mp hi
    exact hn ⟨i,this⟩
  rw [eq]

end Bilder

section Wahl

variable {K : Type} (w : Tabelle K)

/-- K darf auch eine Pause enthalten. Ein Unterschied zwischen
den Texten ist für sich genommen keine korrekte Zuordnung. -/
def invariant := ∀ t, w t false = w t true
def trennt := ∀ p, w false p ≠ w true p

theorem kriterium :
    invariant w ∧ trennt w ↔
      w false false = w false true ∧ w true false = w true true ∧
        w false false ≠ w true true := by
  constructor
  · rintro ⟨hi,ht⟩
    exact ⟨hi false,hi true,by rw [← hi true]; exact ht false⟩
  · rintro ⟨h0,h1,hd⟩
    constructor
    · intro t
      cases t <;> assumption
    · intro p
      cases p
      · rw [h1]
        exact hd
      · rw [← h0]
        exact hd

/-- Die vier Ausgaben sind genau dann eine injektive Funktion
allein des Textes auf den zwei getesteten Leisten. -/
theorem faktorisierung :
    invariant w ∧ trennt w ↔
      ∃ g : Bool → K, Function.Injective g ∧ ∀ t p, w t p = g t := by
  constructor
  · rintro ⟨hi,ht⟩
    refine ⟨fun t => w t false,?_,?_⟩
    · intro i j
      have h := ht false
      cases i <;> cases j <;> simp [h,Ne.symm h]
    · intro t p
      cases p
      · rfl
      · exact (hi t).symm
  · rintro ⟨g,hg,h⟩
    exact ⟨fun t => by rw [h,h],fun p => by rw [h,h]; exact hg.ne (by decide)⟩

theorem richtige_zuordnung (soll : Bool → K) :
    (∀ t p, w t p = soll t) ↔ invariant w ∧ ∀ t, w t t = soll t := by
  constructor
  · exact fun h => ⟨fun t => by rw [h,h],fun t => h t t⟩
  · rintro ⟨hi,h⟩ t p
    have he : w t p = w t t := by
      cases p <;> cases t <;> simp [hi _]
    exact he.trans (h t)

/-- Bei zwei verschiedenen Originalwahlen passt sowohl ein
reiner Textleser als auch ein reiner Leistenleser auf die Diagonale.
In den Mischbildern liefern beide stets verschiedene Wahlen. -/
theorem nur_diagonale (x y : K) (h : x ≠ y) :
    ∃ u v : Tabelle K,
      u false false = x ∧ u true true = y ∧
      (∀ t, u t t = v t t) ∧ (∀ t, u t (!t) ≠ v t (!t)) ∧
      invariant u ∧ trennt u ∧ ¬ invariant v ∧ ¬ trennt v := by
  let g := fun t : Bool => if t then y else x
  refine ⟨fun t _ => g t,fun _ p => g p,rfl,rfl,fun _ => rfl,?_,?_,?_,?_,?_⟩
  · intro t
    cases t <;> simp [g,h,h.symm]
  · exact fun _ => rfl
  · exact fun _ => h
  · exact fun he => h (he false)
  · exact fun he => he false rfl

/-- Wenn eine Originalwahl falsch war, ist dieser Fehler bei
Leisteninvarianz auch im Mischbild vorhanden. -/
theorem fehler (hi : invariant w) (t : Bool) (soll : K) (h : w t t ≠ soll) :
    ∀ p, w t p ≠ soll := by
  intro p
  have eq : w t p = w t t := by cases p <;> cases t <;> simp [hi _]
  rwa [eq]

/-- Gleiche Diagonalwerte schließen die Kombination aus Invarianz
und Trennung aus. Dennoch kann bei jeder einzeln festgehaltenen
Leiste ein Texteffekt vorliegen, jeweils in umgekehrter Richtung. -/
theorem gleiche_diagonale :
    let v : Tabelle Bool := fun t p => xor t p
    v false false = v true true ∧ trennt v ∧ ¬ invariant v := by
  unfold invariant trennt
  decide +kernel

end Wahl

section Folge

abbrev Netz (S B K : Type) := S → B → S × K

variable {S B K : Type} (f : Netz S B K) (s : S)

def wahl (ansicht : Tabelle B) : Tabelle K :=
  fun t p => (f s (ansicht t p)).2

/-- Der Zustand umfasst auch die Rückmeldung der eigenen Handlung.
Fenster null des folgenden Verlaufs entspricht dem ersten neuen
Blick. Die Eingabefolge ist nur im geprüften Bereich relevant. -/
def vor (bilder : ℕ → B) : ℕ → S
  | 0 => s
  | n+1 => (f (vor bilder n) (bilder n)).1

def ausgabe (bilder : ℕ → B) (n : ℕ) :=
  (f (vor f s bilder n) (bilder n)).2

/-- Bei einem über mehrere Fenster fortgesetzten Leistenwechsel
kann eine erste abweichende Wahl auf eine frühere Zustandsänderung
oder auf den Austausch im aktuellen Fenster zurückgehen. -/
theorem zeitpunkt (a b : ℕ → B) (n : ℕ)
    (h : ausgabe f s a n ≠ ausgabe f s b n) :
    (∃ i < n, vor f s a i = vor f s b i ∧ a i ≠ b i ∧
        vor f s a (i+1) ≠ vor f s b (i+1)) ∨
    (vor f s a n = vor f s b n ∧ a n ≠ b n) := by
  classical
  by_cases hn : vor f s a n = vor f s b n
  · right
    refine ⟨hn,?_⟩
    intro he
    exact h (by rw [ausgabe,ausgabe,hn,he])
  · left
    have e : ∃ j, vor f s a j ≠ vor f s b j := ⟨n,hn⟩
    have first := Nat.find_spec e
    have bound := Nat.find_min' e hn
    cases hj : Nat.find e with
    | zero => rw [hj] at first; exact (first rfl).elim
    | succ i =>
      rw [hj] at first bound
      have eq := not_not.mp (Nat.find_min e (m := i) (by omega))
      refine ⟨i,by omega,eq,?_,first⟩
      intro hi
      apply first
      rw [vor,vor,eq,hi]

/-- Mit gleichem vollständigem Folgezustand und identischen
späteren Eingaben ist die Fortsetzung festgelegt. Diese stärkere
Voraussetzung ist durch eine gleiche Taste allein nicht gegeben. -/
theorem fortsetzung (a b : ℕ → B)
    (hs : vor f s a 1 = vor f s b 1)
    (hb : ∀ i, a (i+1) = b (i+1)) (n : ℕ) :
    vor f s a (n+1) = vor f s b (n+1) ∧ ausgabe f s a (n+1) = ausgabe f s b (n+1) := by
  have eq : vor f s a (n+1) = vor f s b (n+1) := by
    induction n with
    | zero => exact hs
    | succ n ih => rw [vor,ih,hb]; rfl
  exact ⟨eq,by rw [ausgabe,ausgabe,eq,hb]⟩

end Folge

section Grenze

/-- Die vier Beispielbilder enthalten genau zwei voneinander
unabhängige Bits. Der erste Schritt gibt das Textbit aus und
speichert wahlweise das Leistenbit oder einen konstanten Wert. -/
def ansicht : Tabelle (Bool × Bool) := fun t p => (t,p)
def beispiel (merken : Bool) : Netz (Option Bool) (Bool × Bool) Bool
  | none, (t,p) => (some (merken && p),t)
  | some v, _ => (some v,v)

def blick (t p : Bool) (n : ℕ) :=
  if n = 0 then ansicht t p else ansicht false false

/-- Beide Systeme stimmen bei allen vier ersten Wahlen überein
und unterscheiden die Texte unabhängig von der Leiste. Nur das
zweite System hält die Leiste fest. Selbst bei identischem Bild
im zweiten Fenster unterscheiden sich dort seine Antworten. -/
theorem nachwirkung :
    let a := beispiel false
    let b := beispiel true
    wahl a none ansicht = wahl b none ansicht ∧
    invariant (wahl b none ansicht) ∧ trennt (wahl b none ansicht) ∧
    ∀ t, blick t false 1 = blick t true 1 ∧
      vor a none (blick t false) 1 = vor a none (blick t true) 1 ∧
      vor b none (blick t false) 1 ≠ vor b none (blick t true) 1 ∧
      ausgabe a none (blick t false) 1 = ausgabe a none (blick t true) 1 ∧
      ausgabe b none (blick t false) 1 ≠ ausgabe b none (blick t true) 1 := by
  refine ⟨rfl,fun _ => rfl,fun _ => (by decide : false ≠ true),?_⟩
  decide +kernel

end Grenze
end Research.PanelCross
