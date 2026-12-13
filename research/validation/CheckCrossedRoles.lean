import Mathlib

/-!
H248. Die Frage q wählt zwischen zwei unabhängig variierten Stellen
der sichtbaren Liste. Bei false ist der erste Buchstabe des letzten
Ordners a gefragt, bei true der letzte Buchstabe des ersten Ordners b.
Beide Stellen haben dieselben zwei möglichen Buchstaben.

Jede Kombination zählt einmal. Eine festgelegte Antwortfunktion gibt
entweder einen der Buchstaben oder keine wertbare Antwort aus.
Die Grenzen setzen voraus, dass keine weitere Beobachtung die jeweils
ausgelassene Information verrät. Sie sind keine Schranken für einzelne
Realisierungen unabhängiger Zufallsentscheidungen.
-/
namespace Research.CrossedRoles

abbrev Regel := Bool → Bool → Bool → Option Bool

def ziel (q a b : Bool) := if q then b else a
def punkt (x : Option Bool) (y : Bool) : ℕ := if x = some y then 1 else 0

def treffer (f : Regel) :=
  punkt (f false false false) false + punkt (f false false true) false +
  punkt (f false true false) true + punkt (f false true true) true +
  punkt (f true false false) false + punkt (f true false true) true +
  punkt (f true true false) false + punkt (f true true true) true

theorem maximal (x : Option Bool) (y : Bool) : punkt x y ≤ 1 := by
  unfold punkt
  split <;> decide

theorem konflikt (x : Option Bool) : punkt x false + punkt x true ≤ 1 := by
  cases x with
  | none => decide
  | some z => cases z <;> decide

theorem voll (f : Regel) :
    treffer f ≤ 8 ∧ (treffer f = 8 ↔ ∀ q a b, f q a b = some (ziel q a b)) := by
  have h (x : Option Bool) (y : Bool) : x = some y ↔ punkt x y = 1 := by
    simp [punkt]
  have h₀ := maximal (f false false false) false
  have h₁ := maximal (f false false true) false
  have h₂ := maximal (f false true false) true
  have h₃ := maximal (f false true true) true
  have h₄ := maximal (f true false false) false
  have h₅ := maximal (f true false true) true
  have h₆ := maximal (f true true false) false
  have h₇ := maximal (f true true true) true
  simp only [treffer,Bool.forall_bool,ziel,Bool.false_eq_true,ite_false,ite_true,h]
  omega

section Auslassung

variable (f : Bool → Bool → Option Bool)

/-- In den zwei gemischten Listen verlangen die Fragen verschiedene
Antworten. In jeder der zwei übrigen Listen sind zwei Treffer möglich. -/
theorem ohne_frage : treffer (fun _ a b => f a b) ≤ 6 := by
  have h₀ := maximal (f false false) false
  have h₁ := konflikt (f false true)
  have h₂ := konflikt (f true false)
  have h₃ := maximal (f true true) true
  simp only [treffer]
  omega

theorem ohne_a : treffer (fun q _ b => f q b) ≤ 6 := by
  have h₀ := konflikt (f false false)
  have h₁ := konflikt (f false true)
  have h₂ := maximal (f true false) false
  have h₃ := maximal (f true true) true
  simp only [treffer]
  omega

theorem ohne_b : treffer (fun q a _ => f q a) ≤ 6 := by
  have h₀ := maximal (f false false) false
  have h₁ := maximal (f false true) true
  have h₂ := konflikt (f true false)
  have h₃ := konflikt (f true true)
  simp only [treffer]
  omega

theorem nur_frage (g : Bool → Option Bool) : treffer (fun q _ _ => g q) ≤ 4 := by
  have h₀ := konflikt (g false)
  have h₁ := konflikt (g true)
  simp only [treffer]
  omega

theorem scharf :
    treffer (fun _ a _ => some a) = 6 ∧ treffer (fun _ _ b => some b) = 6 ∧
    treffer (fun q _ _ => some q) = 4 := by decide

end Auslassung

section Schwelle

/-- Auch eine beliebige gemeinsame Bewertung der beiden Stellen
genügt nicht, solange der Fragenbeitrag nur addiert wird. Die beiden
Konfliktlisten erfordern eine Umkehrung ihrer Rangfolge. -/
theorem additiv (f : Regel) (frage : Bool → ℝ) (inhalt : Bool → Bool → ℝ) (t : ℝ)
    (h : ∀ q a b, f q a b = some true ↔ t ≤ frage q + inhalt a b) :
    treffer f ≤ 7 := by
  obtain ⟨le,eq⟩ := voll f
  by_contra hn
  have richtig := eq.mp (by omega)
  have h₀ := h false false true
  have h₁ := h false true false
  have h₂ := h true false true
  have h₃ := h true true false
  simp [richtig,ziel] at h₀ h₁ h₂ h₃
  linarith

def bit (x : Bool) : ℝ := if x then 1 else 0

/-- Mit dem Schwellenwert zwei ist die obere Grenze erreichbar.
Bei der zweiten Frage wird bereits eines der beiden wahren Bits akzeptiert. -/
theorem sieben :
    let f : Regel := fun q a b => some (if q then a || b else a)
    treffer f = 7 ∧ ∀ q a b, f q a b = some true ↔ 2 ≤ bit q + (2 * bit a + bit b) := by
  refine ⟨by decide,?_⟩
  intro q a b
  cases q <;> cases a <;> cases b <;> norm_num [bit]

/-- Je Ausgang y können zwei getrennte Koinzidenzen genügen.
Jede verbindet eine Frage mit dem an einer Stelle sichtbaren Wert.
Die Sollantwort wird nur zur Prüfung herangezogen. -/
def kontakt (y q a b : Bool) := (!q && (a == y)) || (q && (b == y))

theorem mischung :
    (∀ y q a b, kontakt y q a b = true ↔ ziel q a b = y) ∧
    treffer (fun q a b => some (kontakt true q a b)) = 8 := by decide

end Schwelle

section Lernen

variable {I : Type} (X : Bool → Bool → Bool → Set I)

/-- Pro Merkmal ist nur eine der drei Variablen wirksam. Die
wirksame Variable darf zwischen den Merkmalen wechseln. -/
def isoliert (i : I) :=
  (∀ q a b, i ∈ X q a b ↔ i ∈ X q false false) ∨
  (∀ q a b, i ∈ X q a b ↔ i ∈ X false a false) ∨
  (∀ q a b, i ∈ X q a b ↔ i ∈ X false false b)

def verein (y : Bool) : Set I :=
  {i | ∃ q a b, ziel q a b = y ∧ i ∈ X q a b}

def schnitt (y : Bool) : Set I :=
  {i | ∀ q a b, ziel q a b = y → i ∈ X q a b}

/-- Unter jeder der beiden Antworten gibt es eine Kombination mit
demselben Wert des betrachteten isolierten Merkmals. -/
theorem zeuge (i : I) (h : isoliert X i) (q a b y : Bool) :
    ∃ r c d, ziel r c d = y ∧ (i ∈ X r c d ↔ i ∈ X q a b) := by
  rcases h with hf | ha | hb
  · exact ⟨q,y,y,by simp [ziel],(hf q y y).trans (hf q a b).symm⟩
  · exact ⟨true,a,y,rfl,(ha true a y).trans (ha q a b).symm⟩
  · exact ⟨false,y,b,rfl,(hb false y b).trans (hb q a b).symm⟩

theorem vereinigung (h : ∀ i, isoliert X i) (y : Bool) (i : I) :
    i ∈ verein X y ↔ ∃ q a b, i ∈ X q a b := by
  constructor
  · rintro ⟨q,a,b,_,hi⟩
    exact ⟨q,a,b,hi⟩
  · rintro ⟨q,a,b,hi⟩
    obtain ⟨r,c,d,hy,he⟩ := zeuge X i (h i) q a b y
    exact ⟨r,c,d,hy,he.mpr hi⟩

theorem notwendig (h : ∀ i, isoliert X i) (y : Bool) (i : I) :
    i ∈ schnitt X y ↔ ∀ q a b, i ∈ X q a b := by
  constructor
  · intro hs q a b
    obtain ⟨r,c,d,hy,he⟩ := zeuge X i (h i) q a b y
    exact he.mp (hs r c d hy)
  · exact fun hs q a b _ => hs q a b

/-- Bei vollständiger Kreuzung stimmen beide Mengen auf beiden
Bahnen überein. -/
theorem gleich (h : ∀ i, isoliert X i) :
    verein X false = verein X true ∧ schnitt X false = schnitt X true := by
  constructor
  · ext i
    rw [vereinigung X h,vereinigung X h]
  · ext i
    rw [notwendig X h,notwendig X h]

/-- Idealisierter Unterricht. Jedes der acht Bilder ist genau mit
dem jeweils richtigen optischen Ereignis gepaart. Diese Annahme
muss für die tatsächlichen Signalwege eigens geprüft werden. -/
noncomputable def anzahl (y : Bool) (i : I) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Bool × Bool × Bool =>
    ziel p.1 p.2.1 p.2.2 = y ∧ i ∈ X p.1 p.2.1 p.2.2).card

def bestaetigt (n : ℕ) (y : Bool) : Set I := {i | 2 ≤ n * anzahl X y i}

/-- Ab zwei vollständigen identischen Durchgängen trifft jeder
jemals gepaarte Kontakt die Bestätigungsschwelle. -/
theorem saettigung (n : ℕ) (hn : 2 ≤ n) (y : Bool) :
    bestaetigt X n y = verein X y := by
  classical
  ext i
  have pos : 0 < anzahl X y i ↔ i ∈ verein X y := by
    simp [anzahl,Finset.card_pos,Finset.Nonempty,verein]
  change 2 ≤ n * anzahl X y i ↔ _
  rw [← pos]
  constructor
  · intro h
    exact Nat.pos_of_ne_zero fun eq => by simp [eq] at h
  · exact fun h => hn.trans (Nat.le_mul_of_pos_right n h)

/-- Sind die beiden Mengen die einzigen bahnspezifischen Eingaben,
liefert jede gemeinsame Ausleseregel für ein festes Testbild denselben
Wert an beiden Ausgängen. Ältere Kontakte, zusätzliche Paarungen und
die weitere Motorik sind in dieser Folgerung nicht enthalten. -/
theorem keine_auswahl {Y : Type} (lesen : Set I → Set I → Y)
    (h : ∀ i, isoliert X i) (n : ℕ) (hn : 2 ≤ n) :
    lesen (bestaetigt X n false) (schnitt X false) =
    lesen (bestaetigt X n true) (schnitt X true) := by
  obtain ⟨hv,hs⟩ := gleich X h
  rw [saettigung X n hn,saettigung X n hn,hv,hs]

end Lernen
end Research.CrossedRoles
