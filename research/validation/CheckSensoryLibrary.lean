import Mathlib

/-!
H229. Vergleich der lokalen Regel aus H227 in field_build.py mit
SensoryTrace in learning/sensory_trace.rs. Ein Eingang hat beliebige
Werte mit entscheidbarer Gleichheit. Die Änderung dieses Eingangs
und die Meldung der gemeinsamen Änderungsoptik sind unabhängig.

Die Korrespondenz betrifft die beiden hier formalisierten Übergänge.
Sie setzt dieselben Rohwerte und Signale voraus. Die Ermittlung der
Signale, der Compiler und die Bytekodierung der Dateien liegen außerhalb
dieser Aussage.
-/
namespace Research.SensoryLibrary

structure Signal where
  kopie : Bool
  ruhe : Bool
  optik : Bool

def stabil (u : Signal) := u.ruhe && !u.kopie && !u.optik
def wechsel (u : Signal) := u.ruhe && !u.kopie && u.optik

inductive Spur (T : Type) where
  | empty
  | marked (v : T)
  | once (v : T)
  | confirmed (v : T)
  | active (v : T)
  deriving DecidableEq

/-- Ein fehlender Eintrag steht für ein unmarkiertes Feld.
Der Zähler ist hier eine natürliche Zahl. Die gültigen Werte
und alle bei ihnen ausgeführten Additionen liegen in 0 bis 2. -/
abbrev Eintrag (T : Type) := Option (T × ℕ × Bool)

variable {T : Type}

def parts : Spur T → Eintrag T
  | .empty => none
  | .marked v => some (v,0,false)
  | .once v => some (v,1,false)
  | .confirmed v => some (v,2,false)
  | .active v => some (v,2,true)

def fromParts (v : T) : ℕ → Bool → Option (Spur T)
  | 0, false => some (.marked v)
  | 1, false => some (.once v)
  | 2, false => some (.confirmed v)
  | 2, true => some (.active v)
  | _, _ => none

def laden : Eintrag T → Option (Spur T)
  | none => some .empty
  | some (v,n,a) => fromParts v n a

theorem rundlauf (s : Spur T) : laden (parts s) = some s := by cases s <;> rfl

theorem abgelehnt (v : T) (n : ℕ) (a : Bool) :
    fromParts v n a = none ↔ 2 < n ∨ (a = true ∧ n ≠ 2) := by
  match n with
  | 0 | 1 | 2 => cases a <;> simp [fromParts]
  | n+3 => simp [fromParts]

theorem gespeichert (e : Eintrag T) (s : Spur T) :
    laden e = some s ↔ e = parts s := by
  constructor
  · intro h
    match e with
    | none => simp [laden] at h; rw [← h]; rfl
    | some (v,n,a) =>
      match n with
      | 0 | 1 | 2 => cases a <;> simp [laden,fromParts] at h <;> rw [← h] <;> rfl
      | n+3 => simp [laden,fromParts] at h
  · intro h
    rw [h,rundlauf]

variable [DecidableEq T]

/-- H227 entfernt bei Änderung die alte Markierung und legt
gegebenenfalls einen neuen Eintrag an. Die zweite Schleife
aktualisiert den Zähler nur am unveränderten Feld. -/
def zaehler (e : Eintrag T) (alt roh : T) (u : Signal) : Eintrag T × T :=
  let marke := if roh ≠ alt then
      let v := e.map (·.1) |>.getD alt
      if u.kopie = true ∧ roh ≠ v then some (v,0,false) else none
    else e
  match marke with
  | none => (none,roh)
  | some (v,n,a) =>
    let z := if alt = roh then
        if n = 2 then (n,a || wechsel u)
        else (if stabil u then n+1 else 0,a)
      else (n,a)
    (some (v,z.1,z.2), if z.2 then v else roh)

/-- H229. Die Änderung des Rohwerts hat im Bibliotheksübergang
Vorrang vor dem Wechsel zwischen den Bestätigungsstufen. -/
def advance (s : Spur T) (alt roh : T) (u : Signal) : Spur T × T :=
  if roh ≠ alt then
    let v := ((parts s).map (·.1)).getD alt
    (if u.kopie = true ∧ v ≠ roh then .marked v else .empty,roh)
  else
    let t := match s with
      | .marked v => if stabil u then .once v else .marked v
      | .once v => if stabil u then .confirmed v else .marked v
      | .confirmed v => if wechsel u then .active v else .confirmed v
      | other => other
    (t, match t with | .active v => v | _ => roh)

/-- Gleichheit des Folgeeintrags und des ausgelesenen Wertes.
Sie gilt auch für eine lokale Änderung unterhalb der optischen
Schwelle und für optische Wechsel bei gleichem lokalem Wert. -/
theorem schritt (s : Spur T) (alt roh : T) (u : Signal) :
    zaehler (parts s) alt roh u =
      ((parts (advance s alt roh u).1), (advance s alt roh u).2) := by
  by_cases h : roh = alt
  · subst roh
    cases s <;> cases hs : stabil u <;> cases hw : wechsel u <;>
      simp [zaehler,advance,parts,hs,hw]
  · have hn := Ne.symm h
    by_cases hm : u.kopie = true ∧ ((parts s).map (·.1)).getD alt ≠ roh
    · have he : u.kopie = true ∧ roh ≠ ((parts s).map (·.1)).getD alt := ⟨hm.1,hm.2.symm⟩
      simp [zaehler,advance,h,hn,hm,he]
      rfl
    · have he : ¬ (u.kopie = true ∧ roh ≠ ((parts s).map (·.1)).getD alt) := by
        exact fun hx => hm ⟨hx.1,hx.2.symm⟩
      simp [zaehler,advance,h,hm,he]
      rfl

variable {S : Type}

/-- Das letzte Rohbild wird unabhängig von der Projektion
weitergegeben. Auch ein ruhiges Intervall gehört zur Eingabe. -/
structure Ergebnis (S T : Type) where
  zustand : S
  roh : T
  ausgaben : List T

def folge (f : S → T → T → Signal → S × T) (s : S) (alt : T) :
    List (T × Signal) → Ergebnis S T
  | [] => ⟨s,alt,[]⟩
  | (x,u)::xs =>
    let z := f s alt x u
    let r := folge f z.1 x xs
    ⟨r.zustand,r.roh,z.2 :: r.ausgaben⟩

def speichern (r : Ergebnis (Spur T) T) : Ergebnis (Eintrag T) T :=
  ⟨parts r.zustand,r.roh,r.ausgaben⟩

/-- Alle projizierten Werte und der vollständige lokale Endzustand
stimmen für jede endliche Folge überein. Das gilt damit ebenso nach
jedem Präfix und für jede beliebige Länge der Ruheintervalle. -/
theorem gleich (s : Spur T) (alt : T) (xs : List (T × Signal)) :
    folge zaehler (parts s) alt xs = speichern (folge advance s alt xs) := by
  induction xs generalizing s alt with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨x,u⟩ := e
    simp only [folge,schritt,ih,speichern]

theorem aus_eintrag (e : Eintrag T) (s : Spur T) (h : laden e = some s)
    (alt : T) (xs : List (T × Signal)) :
    folge zaehler e alt xs = speichern (folge advance s alt xs) := by
  rw [(gespeichert e s).mp h,gleich]

omit [DecidableEq T] in
theorem abschnitte (f : S → T → T → Signal → S × T) (s : S) (alt : T)
    (xs ys : List (T × Signal)) :
    let a := folge f s alt xs
    let b := folge f a.zustand a.roh ys
    folge f s alt (xs ++ ys) = ⟨b.zustand,b.roh,a.ausgaben ++ b.ausgaben⟩ := by
  induction xs generalizing s alt with
  | nil => simp [folge]
  | cons e xs ih =>
    obtain ⟨x,u⟩ := e
    simp only [List.cons_append,folge]
    rw [ih]

/-- Austausch am Speicherpunkt. Der vorige Rohwert und die
Folgesignale müssen ebenfalls wieder bereitstehen. Die lokale
Markierung allein enthält die vorangegangene Ruhevorhersage nicht. -/
theorem wechsel_am_speicherpunkt (s : Spur T) (alt : T) (xs ys : List (T × Signal)) :
    let a := folge zaehler (parts s) alt xs
    ∃ t, laden a.zustand = some t ∧
      let b := folge advance t a.roh ys
      folge zaehler (parts s) alt (xs ++ ys) =
        ⟨parts b.zustand,b.roh,a.ausgaben ++ b.ausgaben⟩ := by
  dsimp only
  rw [abschnitte,gleich s alt xs]
  refine ⟨(folge advance s alt xs).zustand,rundlauf _,?_⟩
  simp only [speichern,gleich]

def still : Signal := ⟨false,true,false⟩
def unerwartet : Signal := ⟨false,true,true⟩

/-- Auch nach beliebig langer Ruhe gilt eine bestätigte Spur.
Vor der Überraschung liefert sie weiterhin den aktuellen Rohwert. -/
theorem ruhephase (v roh : T) (n : ℕ) :
    folge advance (.marked v) roh (List.replicate (n+2) (roh,still)) =
      ⟨.confirmed v,roh,List.replicate (n+2) roh⟩ ∧
    advance (.confirmed v) roh roh unerwartet = (.active v,v) := by
  have hs : stabil still = true := rfl
  have hw : wechsel still = false := rfl
  have reif : folge advance (.confirmed v) roh (List.replicate n (roh,still)) =
      ⟨.confirmed v,roh,List.replicate n roh⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp [List.replicate_succ,folge,advance,hw,ih]
  have hu : wechsel unerwartet = true := rfl
  simp [List.replicate_succ,folge,advance,hs,hu,reif]

/-- Eine ausgelassene ruhige Beobachtung ändert hier bei gleicher
nächster Überraschung die Ausgabe. Die Gleichheit der Folgen
rechtfertigt also kein Überspringen identischer Rohbilder. -/
theorem auslassen (v roh : T) (h : v ≠ roh) :
    let a := (advance (.marked v) roh roh still).1
    let b := (advance a roh roh still).1
    (advance a roh roh unerwartet).2 ≠ (advance b roh roh unerwartet).2 := by
  simp [advance,still,stabil,unerwartet,wechsel,h.symm]

end Research.SensoryLibrary
