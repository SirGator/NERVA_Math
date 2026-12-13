import Mathlib

/-!
H232. Die beiden Kontrollarme messen die zeitlichen Kontakte weiter.
Einer trennt ausschließlich die Weitergabe der zeitlichen Ruhe, der
andere zusätzlich die zeitliche Erregung. Die Hemmung ist ein Bit.
Derselbe Wert wird der Feldspur im nächsten Fenster mitgeteilt.

Verglichen werden deterministische Schritte bei gleicher Folge äußerer
Bilder. Die letzte eigene Wahl wird in jedem Arm separat fortgeführt.
Die Aussagen zur Gastaufzeichnung gelten unter dieser Eingabeannahme
bis einschließlich der ersten unterschiedlichen Wahl.
-/
namespace Research.SuccessorIntervention
open Finset

abbrev Kanaele := Finset (Fin 29)

structure Signal where
  bisher : Kanaele
  zusaetzlich : Kanaele
  bildruhe : Bool
  frisch : Bool
  optik : Bool

inductive Arm where
  | beide
  | nurErregung
  | getrennt
  deriving DecidableEq

open Arm

structure Wirkung where
  relais : Kanaele
  hemmung : Bool

/-- Der zeitliche Speicher selbst wird in allen Armen weitergeführt.
Eine frische Ruhevorhersage kann mit der Kopie zusammenfallen. -/
def zeit (m : Signal) (vor kopie : Bool) :=
  m.frisch || (vor && !m.optik && !kopie)

def eingang (a : Arm) (m : Signal) (t : Bool) : Wirkung :=
  ⟨if a = getrennt then m.bisher else m.bisher ∪ m.zusaetzlich,
   m.bildruhe || (a == beide && t)⟩

def zusatz (a : Arm) (m : Signal) (t : Bool) :=
  (a ≠ beide ∧ m.bildruhe = false ∧ t = true) ∨
    (a = getrennt ∧ ¬ m.zusaetzlich ⊆ m.bisher)

/-- Am selben Zustand ist der Unterschied auf beiden Leitungen
vollständig durch nicht schon abgedeckte Beiträge bestimmt. -/
theorem unterschied (a : Arm) (m : Signal) (t : Bool) :
    eingang beide m t ≠ eingang a m t ↔ zusatz a m t := by
  cases a <;> cases h : m.bildruhe <;> cases t <;>
    simp [eingang,zusatz,h]

theorem nur_ruhe (m : Signal) (vor kopie : Bool) :
    eingang beide m (zeit m vor kopie) ≠ eingang nurErregung m (zeit m vor kopie) ↔
      m.bildruhe = false ∧
        (m.frisch = true ∨ (vor = true ∧ m.optik = false ∧ kopie = false)) := by
  simp [unterschied,zusatz,zeit,and_assoc]

/-- Dem abgetrennten Arm genügt die alte Erregung und Bildruhe. -/
theorem getrennte_leitungen (m : Signal) (t : Bool) :
    eingang getrennt m t = ⟨m.bisher,m.bildruhe⟩ := by simp [eingang]

section Vergleich

variable {S B K : Type}

structure Zustand (S K : Type) where
  kern : S
  spur : Bool
  zeitruhe : Bool
  taste : Option K

/-- Der Kernzustand umfasst die vollständige gemeinsame Dynamik
einschließlich der Feldmarkierungen, Uhren und Zufallszustände.
Die Spur erhält die Hemmung des vorigen Fensters. Der Motorschnitt
erhält ausschließlich die weitergeleiteten Vorhersagen. -/
structure Netz (S B K : Type) where
  lesen : S → Bool → Option K → B → S × Signal
  motor : S → Option K → B → Wirkung → S × Option K

variable (f : Netz S B K)

def messung (z : Zustand S K) (b : B) := (f.lesen z.kern z.spur z.taste b).2
def ruhe (z : Zustand S K) (b : B) := zeit (messung f z b) z.zeitruhe z.taste.isSome
def abweichung (a : Arm) (z : Zustand S K) (b : B) :=
  zusatz a (messung f z b) (ruhe f z b)

def schritt (a : Arm) (z : Zustand S K) (b : B) : Zustand S K :=
  let t := ruhe f z b
  let w := eingang a (messung f z b) t
  let neu := f.motor (f.lesen z.kern z.spur z.taste b).1 z.taste b w
  ⟨neu.1,w.hemmung,t,neu.2⟩

theorem deckung (a : Arm) (z : Zustand S K) (b : B) (h : ¬ abweichung f a z b) :
    schritt f beide z b = schritt f a z b := by
  have eq := not_ne_iff.mp (mt (unterschied a (messung f z b) (ruhe f z b)).mp h)
  simp only [schritt,eq]

/-- Bei Abschalten nur der zeitlichen Ruhe ist am selben Zustand
eine Änderung des Strombits exakt eine Änderung der nächsten
Spurinformation. Das neue Spurbit beeinflusst die laufende Wahl
noch nicht. -/
theorem naechste_spur (z : Zustand S K) (b : B) :
    (schritt f beide z b).spur ≠ (schritt f nurErregung z b).spur ↔
      (messung f z b).bildruhe = false ∧ ruhe f z b = true := by
  cases h : (messung f z b).bildruhe <;> simp [schritt,eingang,h]

variable (z : Zustand S K) (bilder : ℕ → B)

def lauf (a : Arm) : ℕ → Zustand S K
  | 0 => z
  | n+1 => schritt f a (lauf a n) (bilder n)

def wahl (a : Arm) (n : ℕ) := (lauf f z bilder a (n+1)).taste

/-- Für die Prüfung auf Deckung genügen die Signale des Hauptarms.
Induktiv ist dann auch die vollständige Vorgeschichte gleich. -/
theorem gleich (a : Arm) (n : ℕ)
    (h : ∀ i < n, ¬ abweichung f a (lauf f z bilder beide i) (bilder i)) :
    lauf f z bilder beide n = lauf f z bilder a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lauf,lauf,deckung _ a _ _ (h n (by omega)),ih (fun i hi => h i (by omega))]

theorem notwendig (a : Arm) (n : ℕ)
    (h : wahl f z bilder beide n ≠ wahl f z bilder a n) :
    ∃ i ≤ n, abweichung f a (lauf f z bilder beide i) (bilder i) := by
  by_contra hn
  push Not at hn
  exact h (congrArg Zustand.taste (gleich f z bilder a (n+1) (fun i hi => hn i (by omega))))

/-- Einmaliges Abtrennen am Zustand unmittelbar vor Wahl n.
Anders als beim vollständigen Kontrolllauf bleibt die gesamte
frühere Folge einschließlich aller Strom- und Spurwirkungen erhalten. -/
def einzeln (a : Arm) (n : ℕ) :=
  (schritt f a (lauf f z bilder beide n) (bilder n)).taste

theorem unmittelbar (a : Arm) (n : ℕ)
    (vor : ∀ i < n, ¬ abweichung f a (lauf f z bilder beide i) (bilder i))
    (h : wahl f z bilder beide n ≠ wahl f z bilder a n) :
    abweichung f a (lauf f z bilder beide n) (bilder n) ∧
    wahl f z bilder a n = einzeln f z bilder a n ∧
    wahl f z bilder beide n ≠ einzeln f z bilder a n := by
  obtain ⟨i,hi,e⟩ := notwendig f z bilder a n h
  have hn : i = n := hi.eq_or_lt.resolve_right fun lt => vor i lt e
  have eq : wahl f z bilder a n = einzeln f z bilder a n := by
    rw [wahl,lauf,einzeln,gleich f z bilder a n vor]
  exact ⟨hn ▸ e,eq,eq ▸ h⟩

/-- Bei Deckung im abweichenden Fenster greift der einmalige
Eingriff dort nicht. Ein Wahlunterschied im Kontrolllauf verlangt
dann mindestens eine frühere Änderung der weitergeleiteten Signale. -/
theorem vorher (a : Arm) (n : ℕ)
    (jetzt : ¬ abweichung f a (lauf f z bilder beide n) (bilder n))
    (h : wahl f z bilder beide n ≠ wahl f z bilder a n) :
    wahl f z bilder beide n = einzeln f z bilder a n ∧
    ∃ i < n, abweichung f a (lauf f z bilder beide i) (bilder i) := by
  constructor
  · exact congrArg Zustand.taste (deckung f a _ _ jetzt)
  · obtain ⟨i,hi,e⟩ := notwendig f z bilder a n h
    exact ⟨i,hi.eq_or_lt.resolve_left (fun eq => jetzt (eq ▸ e)),e⟩

/-- Sind sämtliche zeitlichen Ruhevorhersagen bis einschließlich
Fenster n bereits vom Bild gedeckt, ändert ihr Abtrennen weder
die Wahl noch den danach erreichten Zustand. -/
theorem vollstaendig_gedeckt (n : ℕ)
    (h : ∀ i ≤ n, ruhe f (lauf f z bilder beide i) (bilder i) = true →
      (messung f (lauf f z bilder beide i) (bilder i)).bildruhe = true) :
    lauf f z bilder beide (n+1) = lauf f z bilder nurErregung (n+1) := by
  apply gleich
  intro i hi
  simp only [abweichung,zusatz]
  have e := h i (by omega)
  grind

/-- Vergleich ohne beide zeitlichen Ausgänge. Die alte Projektion
enthält den gesamten gemeinsamen Zustand samt letzter Taste und
Spursignal, lässt aber den separaten zeitlichen Speicher weg. -/
def basis (q : Zustand S K) := (q.kern,q.spur,q.taste)

def alt (q : S × Bool × Option K) (b : B) :=
  let r := f.lesen q.1 q.2.1 q.2.2 b
  let neu := f.motor r.1 q.2.2 b ⟨r.2.bisher,r.2.bildruhe⟩
  (neu.1,r.2.bildruhe,neu.2)

def altlauf : ℕ → S × Bool × Option K
  | 0 => basis z
  | n+1 => alt f (altlauf n) (bilder n)

/-- Bedingte Korrespondenz zur bisherigen Dynamik. Voraussetzung
ist dieselbe Berechnung der früheren Signale und Motorreaktion,
ohne Nebenwirkung der Zusatzmessung auf den gemeinsamen Zustand. -/
theorem ohne_beide (n : ℕ) :
    basis (lauf f z bilder getrennt n) = altlauf f z bilder n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [altlauf,← ih,lauf]
    simp only [basis,schritt,getrennte_leitungen,alt,messung]

end Vergleich

/-- Momentane Deckung kann enden. Eine frische Vorhersage kann
bereits mit der Bildruhe zusammengefallen sein und später ohne
diese weiterwirken, wenn die nächste Optik und die Kopie ausbleiben. -/
theorem nachhalten (a b : Signal) (vor kopie : Bool)
    (ha : a.bildruhe = true) (hf : a.frisch = true)
    (hb : b.bildruhe = false) (ho : b.optik = false) (hn : b.frisch = false) :
    let t := zeit a vor kopie
    eingang beide a t = eingang nurErregung a t ∧
    eingang beide b (zeit b t false) ≠ eingang nurErregung b (zeit b t false) := by
  constructor
  · simp [eingang,ha]
  · simp [unterschied,zusatz,zeit,hb,hf,ho,hn]

section Beispiel

/-- Zwei abstrakte Mechanismen mit gleicher Wahlgeschichte. Im
ersten speichert der Kern die frühere Hemmung. Im zweiten ändert
das frühere Spurbit bei erneutem optischen Wechsel die Erregung.
Ein hinreichend starker Eingang kann trotz Bildhemmung auslösen.
Das Beispiel verwendet keine gemessenen Ströme. -/
def beispiel (ueberSpur : Bool) : Netz Bool Bool Unit where
  lesen := fun s spur _ zweites =>
    let an := zweites && !(ueberSpur && spur)
    (s,⟨if an then {0} else ∅,∅,zweites,!zweites,!zweites || ueberSpur⟩)
  motor := fun s _ _ w =>
    (!ueberSpur && w.hemmung,if 0 ∈ w.relais ∧ s = false then some () else none)

def anfang : Zustand Bool Unit := ⟨false,false,false,none⟩
def bilderfolge (n : ℕ) := decide (n ≠ 0)

/-- Beide Mechanismen lassen die erste Wahl unverändert. Im
zweiten Fenster bewirkt das Abtrennen allein ab diesem Fenster
keine Taste. Erst beim Abtrennen ab Beginn erscheint sie. -/
theorem gleiche_tasten_genuegen_nicht (ueberSpur : Bool) :
    let f := beispiel ueberSpur
    let w := wahl f anfang bilderfolge
    let q := lauf f anfang bilderfolge beide 1
    let r := lauf f anfang bilderfolge nurErregung 1
    w beide 0 = none ∧ w nurErregung 0 = none ∧
    q.spur = true ∧ r.spur = false ∧
    (q.kern = r.kern ↔ ueberSpur = true) ∧
    ¬ abweichung f nurErregung q (bilderfolge 1) ∧
    w beide 1 = none ∧ w nurErregung 1 = some () ∧
    einzeln f anfang bilderfolge nurErregung 1 = none := by
  cases ueberSpur <;> unfold abweichung zusatz <;> decide +kernel

end Beispiel
end Research.SuccessorIntervention
