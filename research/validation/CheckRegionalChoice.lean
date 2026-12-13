import Mathlib

/-!
H274 · Isolierter Nachlauf der Motorzellen mit regionaler Ergänzung.

Der Vergleich setzt eine bestimmte Architektur voraus. W beschreibt
die Umwelt samt Laborablauf, B das Bild, K die tatsächlich ausgeführte
Taste, S den gemeinsamen Zustand von Kern und externer Bildbahn.
Aus derselben Umwelt kommt dasselbe Bild. Bei identischen physischen
Aktionen entwickelt sich die Umwelt identisch. Uhren und Zufallszustände
müssen damit vereinbar sein. Eine Pause oder gesperrte Ausgabe ist none.

Zur Rückmeldung gehören die physische Taste und das globale Hemmungsbit.
Nur die Taste gelangt zur Umwelt. Das Bit geht in die interne Spur ein,
auch in einem Fenster mit Ausgabesperre.

C enthält alle benötigten Kernankünfte mit Bahn und Takt. O enthält die
gemeinsamen optischen Beobachtungen für die Berechnung von Relais und
Hemmung E. Die Varianten unterscheiden sich nur bei O → E. M enthält den
eigenen fortgesetzten Motorzustand. Die Signaturen schließen jeden
direkten Einfluss von M oder E auf den Kern und die Bildbahn aus.
Rückwirkungen über Bild, Tastenkopie und gespeicherte Hemmung bleiben möglich.
-/
namespace Research.RegionalChoice

abbrev Rueckmeldung (K : Type) := Option K × Bool

structure Modell (W B K S C O E M : Type) where
  bild : W → B
  weiter : W → Option K → W
  kern : S → B → Rueckmeldung K → S × C × O
  motor : M → C → E → M × Rueckmeldung K

abbrev Rand (W S K : Type) := W × S × Rueckmeldung K
abbrev Start (W S K M : Type) := Rand W S K × M

section Vergleich

variable {W B K S C O E M : Type}
variable (f : Modell W B K S C O E M) (z : Start W S K M)

def beobachte (x : Rand W S K) : S × C × O :=
  f.kern x.2.1 (f.bild x.1) x.2.2

def naechster (x : Rand W S K) (k : Rueckmeldung K) : Rand W S K :=
  (f.weiter x.1 k.1, (beobachte f x).1, k)

def lesen (a : O → E) (m : M) (daten : C × O) : M × Rueckmeldung K :=
  f.motor m daten.1 (a daten.2)

/-- Zustand zu Beginn des Fensters. Der Motor gibt die physische
Wahl nach einer etwaigen Ausgabesperre an die Umwelt zurück. -/
def lauf (a : O → E) : ℕ → Start W S K M
  | 0 => z
  | i+1 =>
    let vorher := lauf a i
    let aus := lesen f a vorher.2 (beobachte f vorher.1).2
    (naechster f vorher.1 aus.2, aus.1)

def band (a : O → E) (i : ℕ) : C × O :=
  (beobachte f (lauf f z a i).1).2

def live (a : O → E) (i : ℕ) : M × Rueckmeldung K :=
  lesen f a (lauf f z a i).2 (band f z a i)

theorem rueckkopplung (a : O → E) (i : ℕ) :
    (lauf f z a (i+1)).1.2.2 = (live f z a i).2 := rfl

variable (alt neu : O → E)

/-- Aus dem Archiv werden nur C und O übernommen. Der neue Motor
beginnt einmal beim gemeinsamen Anfangswert und entwickelt sich selbst. -/
def motorfolge : ℕ → M
  | 0 => z.2
  | i+1 => (lesen f neu (motorfolge i) (band f z alt i)).1

def isoliert (i : ℕ) : M × Rueckmeldung K :=
  lesen f neu (motorfolge f z alt neu i) (band f z alt i)

/-- Für das Kriterium genügen die isolierten und die aufgezeichneten
Rückmeldungen. Die noch unbekannte Wahl im neuen Gastlauf ist keine Voraussetzung. -/
def gemeinsam (n : ℕ) : Prop :=
  ∀ i < n, (isoliert f z alt neu i).2 = (live f z alt i).2

theorem zustand (n : ℕ) (h : gemeinsam f z alt neu n) :
    (lauf f z neu n).1 = (lauf f z alt n).1 ∧
    (lauf f z neu n).2 = motorfolge f z alt neu n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨rand,motor⟩ := ih (fun j hj => h j (by omega))
    have aus : live f z neu i = isoliert f z alt neu i := by
      simp only [live,isoliert,band,rand,motor]
    change naechster f (lauf f z neu i).1 (live f z neu i).2 =
        naechster f (lauf f z alt i).1 (live f z alt i).2 ∧
      (live f z neu i).1 = (isoliert f z alt neu i).1
    rw [rand,aus,h i (by omega)]
    exact ⟨rfl,rfl⟩

/-- Auch im ersten abweichenden Fenster sind die Eingangsdaten
noch richtig. Die Gleichheit umfasst den neuen Motorzustand nach der Wahl. -/
theorem einschliesslich (n : ℕ) (h : gemeinsam f z alt neu n) (i : ℕ) (hi : i ≤ n) :
    band f z neu i = band f z alt i ∧
    live f z neu i = isoliert f z alt neu i := by
  obtain ⟨rand,motor⟩ := zustand f z alt neu i (fun j hj => h j (hj.trans_le hi))
  simp only [live,isoliert,band,rand,motor,and_self]

theorem erste_abweichung (n : ℕ) (h : gemeinsam f z alt neu n)
    (anders : (isoliert f z alt neu n).2 ≠ (live f z alt n).2) :
    (∀ i < n, (live f z neu i).2 = (live f z alt i).2) ∧
    (live f z neu n).2 ≠ (live f z alt n).2 ∧
    (lauf f z neu (n+1)).1.2.2 ≠ (lauf f z alt (n+1)).1.2.2 := by
  have e := einschliesslich f z alt neu n h
  have diff : (live f z neu n).2 ≠ (live f z alt n).2 := by
    rw [(e n le_rfl).2]
    exact anders
  refine ⟨?_,diff,diff⟩
  intro i hi
  rw [(e i hi.le).2]
  exact h i hi

end Vergleich

section Grenzen

/-- Konstantes Bild. Die erste Taste hängt nur vom Relais ab,
anschließend kopiert der Motor die vom Kern gemeldete vorige Taste. -/
def spiegel : Modell Unit Unit Bool Unit (Option Bool) Unit Bool Unit where
  bild := id
  weiter := fun w _ => w
  kern := fun s _ k => (s,k.1,())
  motor := fun m c e => (m,some (c.getD e),false)

def anfang : Start Unit Unit Bool Unit := (((),(),none,false),())
def aus : Unit → Bool := fun _ => false
def ein : Unit → Bool := fun _ => true

/-- Alle Bilder bleiben identisch. Schon die andere Kopie kann
die Wiederverwendung des nächsten Kerns unzulässig machen. -/
theorem gleiches_bild :
    (∀ i, spiegel.bild (lauf spiegel anfang aus i).1.1 =
      spiegel.bild (lauf spiegel anfang ein i).1.1) ∧
    live spiegel anfang ein 0 = isoliert spiegel anfang aus ein 0 ∧
    (live spiegel anfang ein 0).2 ≠ (live spiegel anfang aus 0).2 ∧
    (live spiegel anfang ein 1).2 ≠ (isoliert spiegel anfang aus ein 1).2 := by
  exact ⟨fun _ => rfl, rfl, by decide, by decide⟩

/-- Eine erste stille Wahl verbirgt unterschiedlichen Motorzustand.
Ein Neustart mit dem jeweils archivierten Motor würde den Unterschied
im zweiten Fenster übersehen, obwohl die Kernankünfte noch stimmen. -/
def speicher : Modell Unit Unit Bool Unit Unit Unit Bool Bool where
  bild := id
  weiter := fun w _ => w
  kern := fun s _ _ => (s,(),())
  motor := fun m _ e => (e,(if m then some true else none),false)

def leer : Start Unit Unit Bool Bool := (((),(),none,false),false)

theorem fortsetzen :
    (live speicher leer ein 0).2 = (live speicher leer aus 0).2 ∧
    (lauf speicher leer ein 1).2 ≠ (lauf speicher leer aus 1).2 ∧
    (isoliert speicher leer aus ein 1).2.1 = some true ∧
    (lesen speicher ein (lauf speicher leer aus 1).2 (band speicher leer aus 1)).2.1 = none := by
  decide

/-- Beide Varianten pausieren im ersten Fenster. Bei gleichem Bild kann
allein die andere Hemmung über die Spur die nächste Wahl verändern.
Der Abbruch allein beim ersten Tastenunterschied wäre daher zu spät. -/
def spur : Modell Unit Unit Bool Unit Bool Unit Bool Unit where
  bild := id
  weiter := fun w _ => w
  kern := fun s _ k => (s,k.2,())
  motor := fun m c e => (m,(if c then some true else none),e)

theorem hemmung :
    (live spur anfang ein 0).2.1 = none ∧ (live spur anfang aus 0).2.1 = none ∧
    (live spur anfang ein 0).2.2 ≠ (live spur anfang aus 0).2.2 ∧
    (live spur anfang ein 1).2.1 = some true ∧
    (isoliert spur anfang aus ein 1).2.1 = none := by
  decide

end Grenzen

section Rang

/-- Nur der eindeutige höchste positive Impulsrang kann eine Taste
liefern. Die folgenden Zahlen vergleichen je zwei Bahnen. Die übrigen
Ränge müssen für einen Gesamtsieg gesondert geprüft werden. -/
abbrev Rang := ℕ ×ₗ ℤ ×ₗ ℕ

def rang (impulse erster ankuenfte : ℕ) : Rang :=
  toLex (impulse,toLex (-(erster : ℤ),ankuenfte))

theorem vergleich (n t a m u b : ℕ) :
    rang n t a < rang m u b ↔
      n < m ∨ (n = m ∧ (u < t ∨ (t = u ∧ a < b))) := by
  simp [rang,Prod.Lex.toLex_lt_toLex]

/-- H273, Fenster 9. In Versuch 8 entscheidet bei gleichem Impulsrang
der Kern zugunsten von p gegenüber y. In Versuch 9 gewinnt x gegenüber
p schon durch den zusätzlichen Impuls. Die Tupel sind vorgegebene Daten. -/
theorem fenster_neun :
    rang 18 1 989 < rang 18 1 1027 ∧ rang 18 1 1042 < rang 19 1 996 := by
  norm_num [vergleich]

end Rang
end Research.RegionalChoice
