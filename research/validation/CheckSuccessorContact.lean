import Mathlib

/-!
H233. Der einzelne gerichtete Kontakt aus learning/successor_contact.rs
erhält zwei Bits. Die zeitliche Zuordnung erfolgt außerhalb des Kontakts.
Geprüft werden der Übergang eines gültigen Bytes, seine Messwerte und
der Zusammenhang mit der Koinzidenzzählung aus H230.

Die Prüfung modelliert die Bytewerte. Speicherlayout, Compiler,
Dateiformat und die Anwendung in der Motorik werden nicht vorausgesagt.
-/
namespace Research.SuccessorContact

abbrev Kontakt := Fin 3
abbrev Paar := Bool × Bool

def byte (k : Kontakt) := UInt8.ofNat k.val

def laden (w : UInt8) : Option Kontakt :=
  if h : w.toNat < 3 then some ⟨w.toNat,h⟩ else none

theorem rundlauf (k : Kontakt) : laden (byte k) = some k := by
  fin_cases k <;> decide

theorem ungueltig (w : UInt8) : laden w = none ↔ 2 < w.toNat := by
  unfold laden
  split <;> simp <;> omega

theorem gueltig (w : UInt8) (k : Kontakt) : laden w = some k ↔ byte k = w := by
  constructor
  · intro h
    unfold laden at h
    split at h
    · obtain rfl := Option.some.inj h
      simp [byte]
    · contradiction
  · intro h
    rw [← h,rundlauf]

def bestaetigt (w : UInt8) := w == 2

def update (w : UInt8) (p : Paar) : UInt8 × Bool :=
  if p.1 && p.2 && !bestaetigt w then (w+1,true) else (w,false)

def beide (p : Paar) := p.1 && p.2
def schritt (k : Kontakt) (p : Paar) : Kontakt :=
  ⟨if beide p then min 2 (k.val+1) else k.val,by split <;> omega⟩

/-- Alle zwölf gültigen lokalen Übergänge. Die Meldung von update
bedeutet Zunahme. Die Bestätigung ist ein dauerhafter Zustand und
kann auch ohne erneute Zunahme vorliegen. -/
theorem lokal (k : Kontakt) (p : Paar) :
    let r := update (byte k) p
    r.1 = byte (schritt k p) ∧
    r.1.toNat = k.val + r.2.toNat ∧
    (r.2 = true ↔ beide p = true ∧ k.val < 2) ∧
    (bestaetigt r.1 = true ↔ (schritt k p).val = 2) := by
  obtain ⟨a,b⟩ := p
  fin_cases k <;> cases a <;> cases b <;> decide

def lauf (k : Kontakt) (xs : List Paar) := xs.foldl schritt k

def meldungen (w : UInt8) : List Paar → UInt8 × List Bool
  | [] => (w,[])
  | p :: ps =>
    let r := update w p
    let s := meldungen r.1 ps
    (s.1,r.2 :: s.2)

/-- Der Beweis gilt für jeden Anfangswert und für jedes Präfix
der Beobachtungen. Die Zahl der Änderungsmeldungen ist exakt die
Zunahme über das gesamte Teilstück. -/
theorem praefix (k : Kontakt) (xs : List Paar) :
    let r := meldungen (byte k) xs
    r.1 = byte (lauf k xs) ∧
    k.val + r.2.count true = (lauf k xs).val ∧ r.2.length = xs.length := by
  induction xs generalizing k with
  | nil => simp [meldungen,lauf]
  | cons p ps ih =>
    obtain ⟨hw,hd,_,_⟩ := lokal k p
    obtain ⟨er,anz,len⟩ := ih (schritt k p)
    have h : (schritt k p).val = k.val + (update (byte k) p).2.toNat := by
      rw [hw] at hd
      have hj (i : Kontakt) : (byte i).toNat = i.val := by fin_cases i <;> decide
      rwa [hj] at hd
    change (meldungen (byte k) (p :: ps)).1 = byte (lauf (schritt k p) ps) ∧
      k.val + (meldungen (byte k) (p :: ps)).2.count true = (lauf (schritt k p) ps).val ∧ _
    simp only [meldungen,hw,er,List.count_cons,List.length_cons,len]
    cases hb : (update (byte k) p).2 <;> simp [hb] at h ⊢ <;> omega

theorem saettigung (k : Kontakt) (xs : List Paar) :
    (lauf k xs).val = min 2 (k.val + xs.countP beide) := by
  induction xs generalizing k with
  | nil => simp [lauf]; omega
  | cons p ps ih =>
    change (lauf (schritt k p) ps).val = _
    rw [ih,List.countP_cons]
    simp only [schritt]
    split <;> omega

theorem messung (k : Kontakt) (xs : List Paar) :
    let r := meldungen (byte k) xs
    r.2.count true = min (2 - k.val) (xs.countP beide) ∧
    (bestaetigt r.1 = true ↔ 2 ≤ k.val + xs.countP beide) := by
  obtain ⟨hw,hd,_⟩ := praefix k xs
  have ha (j : Kontakt) : bestaetigt (byte j) = true ↔ j.val = 2 := by fin_cases j <;> decide
  dsimp only
  rw [hw,ha,saettigung]
  rw [saettigung] at hd
  omega

/-- Die ursprüngliche Schleife aus H231 prüft zuerst die frühere
Quelle und danach Ziel und Obergrenze des Zählers. -/
def bisher (w : UInt8) (p : Paar) : UInt8 × Bool :=
  if p.1 then
    if p.2 = true ∧ w < 2 then (w+1,true) else (w,false)
  else (w,false)

def original (w : UInt8) : List Paar → UInt8 × List Bool
  | [] => (w,[])
  | p :: ps =>
    let r := bisher w p
    let s := original r.1 ps
    (s.1,r.2 :: s.2)

/-- Gleich sind an jeder Teilfolge ab gleichem gültigem Zustand
das letzte Byte und die geordnete Folge aller Änderungsmeldungen. -/
theorem vergleich (k : Kontakt) (xs : List Paar) :
    original (byte k) xs = meldungen (byte k) xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons p ps ih =>
    have eq : bisher (byte k) p = update (byte k) p := by
      obtain ⟨a,b⟩ := p
      fin_cases k <;> cases a <;> cases b <;> decide
    simp only [original,meldungen,eq,(lokal k p).1,ih]

theorem geteilt (w : UInt8) (xs ys : List Paar) :
    let a := meldungen w xs
    let b := meldungen a.1 ys
    meldungen w (xs ++ ys) = (b.1,a.2 ++ b.2) := by
  induction xs generalizing w with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append,meldungen]
    rw [ih]

section Strom

/-! Die Quelle kann für eine beliebige der 29 optischen Antworten
stehen. Das Ziel ist eine optische Antwort oder bei H230 das
Ausbleiben von Änderungsmerkmalen. -/

variable {T : Type} (quelle ziel : T → Bool)

def paare (vor : Bool) : List T → List Paar
  | [] => []
  | b :: bs => (vor,ziel b) :: paare (quelle b) bs

def letzter (vor : Bool) (xs : List T) := xs.foldl (fun _ x => quelle x) vor

theorem anschluss (vor : Bool) (xs ys : List T) :
    paare quelle ziel vor (xs ++ ys) =
      paare quelle ziel vor xs ++ paare quelle ziel (letzter quelle vor xs) ys := by
  induction xs generalizing vor with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append,paare,letzter,List.foldl_cons]
    rw [ih]
    rfl

/-- Der Speicherpunkt umfasst das Byte und das letzte Quellenbit.
Die Meldungen beider Teilstücke ergeben exakt dieselbe Folge wie
die ununterbrochene Ausführung, einschließlich des Übergangs
über die Schnittstelle. -/
theorem fortsetzen (k : Kontakt) (vor : Bool) (xs ys : List T) :
    let a := meldungen (byte k) (paare quelle ziel vor xs)
    ∃ j, laden a.1 = some j ∧
      let b := meldungen (byte j) (paare quelle ziel (letzter quelle vor xs) ys)
      meldungen (byte k) (paare quelle ziel vor (xs ++ ys)) = (b.1,a.2 ++ b.2) := by
  let ps := paare quelle ziel vor xs
  have hw := (praefix k ps).1
  dsimp only
  refine ⟨lauf k ps,?_,?_⟩
  · exact (gueltig _ _).mpr hw.symm
  · rw [anschluss,geteilt]
    rw [← hw]

def eingang (p : T × T) : Paar := (quelle p.1,ziel p.2)

theorem nachbarn (a : T) (xs : List T) :
    paare quelle ziel (quelle a) xs = ((a :: xs).zip xs).map (eingang quelle ziel) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    change (quelle a,ziel b) :: paare quelle ziel (quelle b) xs =
      (quelle a,ziel b) :: ((b :: xs).zip xs).map (eingang quelle ziel)
    rw [ih]

/-- Anschluss an H230. Dessen Kandidatenpaare sind xs.zip xs.tail.
Das erste Bild hat ein falsches Quellenbit als Vorgänger und kann
keinen Kontakt erhöhen. Es gibt keinen Umlauf am Ende. -/
theorem h230 (xs : List T) :
    (lauf 0 (paare quelle ziel false xs)).val =
      min 2 ((xs.zip xs.tail).countP (fun p => quelle p.1 && ziel p.2)) := by
  rw [saettigung]
  cases xs with
  | nil => rfl
  | cons a xs =>
    rw [paare,nachbarn,List.countP_cons,List.countP_map]
    simp [beide,eingang,Function.comp_def]

end Strom

section Grenzen

/-- Beide Teilstücke beginnen mit demselben gespeicherten Byte.
Wird das Quellenbit vergessen, geht die zweite Koinzidenz verloren. -/
theorem grenze_am_schnitt :
    let xs := [(true,false),(false,true),(true,false)]
    let ys := [(false,true)]
    let a := lauf 0 (paare Prod.fst Prod.snd false xs)
    a = 1 ∧ letzter Prod.fst false xs = true ∧
      lauf a (paare Prod.fst Prod.snd true ys) = 2 ∧
      lauf a (paare Prod.fst Prod.snd false ys) = 1 := by
  decide +kernel

/-- Auch zwei zufällige Treffer mit einer Unterbrechung genügen.
Keine beliebig lange widersprechende Fortsetzung hebt das auf.
Der Kontakt beobachtet ausschließlich die beiden lokalen Bits. -/
theorem zufall (xs : List Paar) :
    let spur : List Paar := [(true,true),(true,false),(true,true)]
    (lauf 0 (spur ++ xs)).val = 2 ∧
      (meldungen (byte 2) xs).2.count true = 0 := by
  have h := (messung 2 xs).1
  refine ⟨?_,by simpa using h⟩
  rw [saettigung,List.countP_append]
  have hin : [(true,true),(true,false),(true,true)].countP beide = 2 := by decide
  rw [hin]
  omega

end Grenzen
end Research.SuccessorContact
