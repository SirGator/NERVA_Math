import Mathlib

/-!
H226. Ein Sehfeld liefert jeweils einen Code. Die Bestätigung geschieht
am Ort vor dem Zusammenfassen gleicher Codes. Die Rechnung endet bei
der ersten Auslese nach einer unerwarteten sichtbaren Änderung.
Die Vergleichsansicht wird nur in der Auswertung verwendet.
-/
namespace Research.LocatedTrace

structure Spur where
  wert : ℕ
  basis : ℕ
  zahl : ℕ

structure Bild where
  code : ℕ
  kopie : Bool
  ruhe : Bool
  wechsel : Bool

/-- Gleiche Werte bedeuten, dass es keine Markierung gibt. -/
def start (a : ℕ) : Spur := ⟨a,a,0⟩

def passt (s : Spur) (e : Bild) : Prop :=
  s.basis ≠ s.wert ∧ e.code = s.wert ∧ e.kopie = false ∧ e.ruhe = true ∧ e.wechsel = false

instance (s : Spur) (e : Bild) : Decidable (passt s e) := by
  unfold passt
  infer_instance

/-- Eine Änderung des Feldes bei Kopie behält die Basis. Bei einem
weiteren abweichenden Code beginnt die Bestätigung von vorn. -/
def schritt (s : Spur) (e : Bild) : Spur :=
  ⟨e.code, if e.code = s.wert ∨ e.kopie = true then s.basis else e.code,
   if passt s e then min 2 (s.zahl + 1)
   else if e.code = s.wert ∧ s.zahl = 2 then 2 else 0⟩

def gueltig (s : Spur) := s.zahl ≤ 2 ∧ (s.basis = s.wert → s.zahl = 0)

theorem invariant (s : Spur) (xs : List Bild) (hs : gueltig s) :
    gueltig (xs.foldl schritt s) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons e xs ih =>
    apply ih
    refine ⟨by simp only [schritt]; split_ifs <;> omega, ?_⟩
    by_cases h : e.code = s.wert
    · simp only [schritt,h, true_or, ite_true]
      intro gleich
      simp [passt,gleich,hs.2 gleich]
    · simp [schritt,passt,h]

theorem loeschen (s : Spur) (e : Bild) (h : e.code ≠ s.wert)
    (hx : e.kopie = false ∨ e.code = s.basis) : schritt s e = start e.code := by
  rcases hx with hx | hx <;> simp [schritt,start,passt,h,hx]
  grind

theorem dritte_kennung (s : Spur) (e : Bild) (h : e.code ≠ s.wert)
    (hk : e.kopie = true) (ha : e.code ≠ s.basis) :
    schritt s e = ⟨e.code,s.basis,0⟩ ∧ (schritt s e).basis ≠ (schritt s e).wert := by
  simp [schritt,passt,h,hk,ha.symm]

/-- Beliebig viele weitere Codes mit eigener Kopie erhalten die
ursprüngliche Basis, auch bei zwischenzeitlicher Rückkehr. -/
theorem kopien (s : Spur) (xs : List Bild) (h : ∀ e ∈ xs, e.kopie = true) :
    (xs.foldl schritt s).basis = s.basis := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    rw [List.foldl_cons,ih _ (fun x hx => h _ (List.mem_cons_of_mem _ hx))]
    simp [schritt,h e (by simp)]

theorem abbruch (s : Spur) (e : Bild) (h : ¬ passt s e) (h0 : s.zahl < 2) :
    (schritt s e).zahl = 0 := by simp [schritt,h,h0.ne]

theorem reif (s : Spur) (e : Bild) (h : e.code = s.wert) (h2 : s.zahl = 2) :
    schritt s e = s := by
  simp [schritt,h,h2]
  rw [← h2]

theorem zwei (s : Spur) (a b : Bild) (h0 : s.zahl = 0) :
    (schritt (schritt s a) b).zahl = 2 ↔ passt s a ∧ passt (schritt s a) b := by
  have klein (u : Spur) (e : Bild) (hu : u.zahl < 2) : (schritt u e).zahl =
      if passt u e then min 2 (u.zahl+1) else 0 := by simp [schritt,hu.ne]
  have erste := klein s a (by omega)
  have h : (schritt s a).zahl < 2 := by rw [erste]; split <;> omega
  rw [klein _ _ h,erste,h0]
  by_cases ha : passt s a <;> by_cases hb : passt (schritt s a) b <;> simp [ha,hb]

/-- Auslese vor der Fortschreibung. Die globale optische Änderung
und die Änderung des einzelnen Codes sind getrennte Größen. -/
def lesen (s : Spur) (e : Bild) :=
  if e.kopie = false ∧ e.ruhe = true ∧ e.wechsel = true ∧ e.code = s.wert ∧
     s.basis ≠ s.wert ∧ s.zahl = 2 then s.basis else e.code

def still (a : ℕ) : Bild := ⟨a,false,true,false⟩
def neu (a : ℕ) : Bild := ⟨a,false,true,true⟩

def bestaetigt (s : Spur) : Spur :=
  schritt (schritt s (still s.wert)) (still s.wert)

/-- Nach zwei stabilen Übergängen wird genau an gleich gebliebenen
Feldern die Basis gelesen. Ist keine Markierung vorhanden, ist die
Basis ohnehin der Feldwert. -/
theorem auslesen (s : Spur) (c : ℕ) :
    lesen (bestaetigt s) (neu c) = if c = s.wert then s.basis else c := by
  by_cases h : s.basis = s.wert
  · simp [lesen,neu,bestaetigt,still,schritt,h]
  · simp [lesen,neu,bestaetigt,still,schritt,passt,h]

theorem aus_folge (a : ℕ) (xs : List Bild) (h : ∀ e ∈ xs, e.kopie = true) (c : ℕ) :
    let s := xs.foldl schritt (start a)
    lesen (bestaetigt s) (neu c) = if c = s.wert then a else c := by
  dsimp only
  rw [auslesen,kopien _ _ h]
  rfl

section Vergleich

variable {F : Type}

/-- Nach einem beliebigen Eigenverlauf mit Basis a und letztem Wert
b lässt sich die Auslese nach Bestätigung auf drei Werte reduzieren. -/
def feld (a b c : ℕ) := if c = b then a else c

def antwort (a b c : F → ℕ) := fun i => feld (a i) (b i) (c i)
def pool (f : F → ℕ) := Set.range f
def wirkung (a b : F → ℕ) := {i | a i ≠ b i}

theorem zusammen (s : F → Spur) (c : F → ℕ) :
    pool (fun i => lesen (bestaetigt (s i)) (neu (c i))) =
      pool (antwort (fun i => (s i).basis) (fun i => (s i).wert) c) := by
  simp only [auslesen]
  rfl

/-- a ist die Basis, b die Ansicht mit alter Ausgabe, r die
Vergleichsansicht nur mit neuem Text, c die Ansicht mit beidem.
Voraussetzung ist lokale Überlagerung. Wo eine Änderung fehlt,
bleibt die andere im kombinierten Bild genau erhalten. -/
def lokal (a b r c : F → ℕ) :=
  ∀ i, (a i = b i → c i = r i) ∧ (a i = r i → c i = b i)

/-- Ein Fehler nach Bestätigung ist nur in einem Feld möglich,
das beide Änderungen betrifft. -/
theorem fehler (a b r c : F → ℕ) (h : lokal a b r c) :
    wirkung (antwort a b c) r ⊆ wirkung a b ∩ wirkung a r := by
  intro i hi
  change feld (a i) (b i) (c i) ≠ r i at hi
  constructor
  · intro hb
    have hc := (h i).1 hb
    unfold feld at hi
    split at hi <;> grind
  · intro hr
    exact hi (by simp [feld,(h i).2 hr,hr])

theorem getrennt (a b r c : F → ℕ) (h : lokal a b r c)
    (hd : Disjoint (wirkung a b) (wirkung a r)) :
    antwort a b c = r ∧ pool (antwort a b c) = pool r := by
  have eq : antwort a b c = r := by
    funext i
    by_contra hn
    have hx := fehler a b r c h (show i ∈ wirkung (antwort a b c) r from hn)
    exact Set.disjoint_left.mp hd hx.1 hx.2
  exact ⟨eq,congrArg pool eq⟩

/-- Jeder überzählige Code wird in mindestens einem gemeinsamen
Wirkfeld ausgegeben. Jeder fehlende Code steht im Vergleich in
mindestens einem solchen Feld. Gleiche Codes an anderen Orten
können Feldfehler beim Poolen verdecken. -/
theorem eingrenzen (a b r c : F → ℕ) (h : lokal a b r c) :
    let gemeinsam := wirkung a b ∩ wirkung a r
    (pool (antwort a b c) \ pool r) ⊆ (antwort a b c) '' gemeinsam ∧
    (pool r \ pool (antwort a b c)) ⊆ r '' gemeinsam := by
  constructor
  · rintro x ⟨⟨i,rfl⟩,hne⟩
    exact ⟨i,fehler a b r c h (fun he => hne ⟨i,he.symm⟩),rfl⟩
  · rintro x ⟨⟨i,rfl⟩,hne⟩
    exact ⟨i,fehler a b r c h (fun he => hne ⟨i,he⟩),rfl⟩

/-- Gleiche Kennung an zwei Orten. Beim Wechsel erhält der zweite
Ort den bisherigen Code des ersten. Der zweite Beitrag überlebt
die Korrektur des ersten. -/
theorem zwei_orte (x y : ℕ) (h : x ≠ y) :
    let a := fun _ : Bool => x
    let b := fun i : Bool => if i then y else x
    let r := fun i : Bool => if i then x else y
    let c := fun _ : Bool => y
    y ∈ pool b ∧ y ∈ pool c ∧ y ∈ pool (antwort a b c) ∧ pool (antwort a b c) = pool r := by
  refine ⟨⟨true,rfl⟩,⟨true,rfl⟩,⟨false,?_⟩,?_⟩
  · simp [antwort,feld,h.symm]
  · apply congrArg pool
    funext i
    cases i <;> simp [antwort,feld,h.symm]

end Vergleich

section Beispiel

/-- 9 Spalten und 8 Zeilen. Die alte Ausgabe verdunkelt nur
Pixel (1,0), der neue Text nur Pixel (2,0). Beide Pixel liegen in
beiden 8×8-Feldern mit linkem Rand 0 oder 1. -/
def dunkel (alt text : Bool) (x y : ℕ) :=
  y == 0 && ((alt && x == 1) || (text && x == 2))

theorem pixel_getrennt (x y : ℕ) :
    ¬ (dunkel true false x y = true ∧ dunkel false true x y = true) := by
  simp [dunkel]
  grind

/-- Bit x + 8·y des Feldes steht für einen dunklen Pixel. -/
def muster (alt text : Bool) (links : Fin 2) : ℕ :=
  ((List.range 64).map fun j =>
    if dunkel alt text (links.val + j % 8) (j / 8) then 2^j else 0).sum

theorem musterwerte :
    muster false false 0 = 0 ∧ muster false false 1 = 0 ∧
    muster true false 0 = 2 ∧ muster true false 1 = 1 ∧
    muster false true 0 = 4 ∧ muster false true 1 = 2 ∧
    muster true true 0 = 6 ∧ muster true true 1 = 3 := by
  decide +kernel

/-- Im Vergleich fehlen die alten Pixel. Die Auslese lässt beide
gemischten Codes unverändert, weil beide Felder gerade gewechselt
haben. Die Referenz enthält keinen davon. -/
theorem kollision :
    let a := muster false false
    let b := muster true false
    let r := muster false true
    let c := muster true true
    lokal a b r c ∧
      (∀ i, i ∈ wirkung a b ∩ wirkung a r) ∧
      antwort a b c = c ∧ pool (antwort a b c) ≠ pool r := by
  obtain ⟨a0,a1,b0,b1,r0,r1,c0,c1⟩ := musterwerte
  dsimp only
  have eq : antwort (muster false false) (muster true false) (muster true true) =
      muster true true := by
    funext i
    fin_cases i <;> simp [antwort,feld,b0,b1,c0,c1]
  rw [eq]
  refine ⟨?_,?_,rfl,?_⟩
  · intro i
    fin_cases i <;> simp [a0,a1,b0,b1,r0,r1]
  · intro i
    fin_cases i <;> simp [wirkung,a0,a1,b0,b1,r0,r1]
  · intro he
    have hc : 6 ∈ pool (muster true true) := ⟨0,c0⟩
    rw [he] at hc
    obtain ⟨i,hi⟩ := hc
    fin_cases i <;> simp [r0,r1] at hi

end Beispiel
end Research.LocatedTrace
