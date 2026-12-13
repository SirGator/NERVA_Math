import Mathlib

/-!
H223. Das Netz läuft über die Auftragsgrenze weiter. Am Anfang
des zweiten Auftrags gehören der vollständige interne Zustand
einschließlich Uhren und Zufallszuständen sowie die letzte eigene
Taste zum Vergleich. Ein äußerer Wechsel der Gastansicht setzt
diese Größen nicht zurück.

Die Aufgabenkennungen und die Zuordnung sichtbarer Ergebniszeilen
sind Größen der externen Prüfung. Der Netzschritt erhält allein
den eigenen Zustand, das Sensorbild und die eigene Tastenkopie.
-/
namespace Research.FollowTask

inductive Taste
  | l | s | p | w | d | enter | sonstige
  deriving DecidableEq

open Taste

/-- Die zwei verschiedenen vollständigen Folgen im zweiten Auftrag. -/
def befehl : Bool → List Taste
  | false => [l,s,enter]
  | true => [p,w,d,enter]

theorem verschieden (a b : Bool) (h : a ≠ b) : befehl a ≠ befehl b := by
  cases a <;> cases b <;> simp_all [befehl]

section Bilder

abbrev Zustand (S : Type) := S × Option Taste
abbrev Netz (S B : Type) := S → B → Option Taste → Zustand S

variable {S B : Type} (f : Netz S B) (offen : ℕ → Bool)

/-- Auch während einer gesperrten Vorschau ändert sich der innere
Zustand. Nur die tatsächlich ausgeführte Wahl gelangt als Kopie
in den Folgeschritt. -/
def lauf (z : Zustand S) (bild : ℕ → B) : ℕ → Zustand S
  | 0 => z
  | n+1 =>
    let vorher := lauf z bild n
    let neu := f vorher.1 (bild n) vorher.2
    (neu.1, if offen n then neu.2 else none)

def wahl (z : Zustand S) (bild : ℕ → B) (n : ℕ) :=
  (lauf f offen z bild (n+1)).2

def eingabe (z : Zustand S) (bild : ℕ → B) (n : ℕ) :=
  (List.range n).filterMap (wahl f offen z bild)

variable (u v : Zustand S) (x y : ℕ → B)

theorem gleich (n : ℕ) (hz : u = v) (hb : ∀ i < n, x i = y i) :
    lauf f offen u x n = lauf f offen v y n := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [lauf, lauf, ih (fun i hi => hb i (by omega)), hb n (by omega)]

/-- Insbesondere für die erste verschiedene Wahl muss ein
unterscheidbares Bild spätestens in diesem Fenster vorliegen,
sofern die Vorgeschichte im Anfangszustand identisch ist. -/
theorem erste_wahl (n : ℕ) (hz : u = v)
    (hw : wahl f offen u x n ≠ wahl f offen v y n) :
    ∃ i ≤ n, x i ≠ y i := by
  by_contra hn
  push Not at hn
  exact hw (congrArg Prod.snd (gleich f offen u v x y (n+1) hz (fun i hi => hn i (by omega))))

/-- Auch bei Wertung der vollständigen Folgen ohne Pausen muss ein
Bildunterschied spätestens bei der ersten abweichenden Wahl vorliegen.
Das Bild nach dieser Taste wäre als Erklärung bereits zu spät. -/
theorem erste_differenz (n : ℕ) (a b : Bool) (hab : a ≠ b)
    (ha : eingabe f offen u x n = befehl a) (hb : eingabe f offen v y n = befehl b) :
    u ≠ v ∨ ∃ j < n, (∀ i < j, wahl f offen u x i = wahl f offen v y i) ∧
      wahl f offen u x j ≠ wahl f offen v y j ∧ ∃ i ≤ j, x i ≠ y i := by
  by_cases hz : u = v
  · right
    have diff : ∃ i, i < n ∧ wahl f offen u x i ≠ wahl f offen v y i := by
      by_contra hn
      push Not at hn
      apply verschieden a b hab
      rw [← ha, ← hb, eingabe, eingabe]
      exact List.filterMap_congr fun i hi => hn i (List.mem_range.mp hi)
    classical
    let j := Nat.find diff
    obtain ⟨hj,hw⟩ := Nat.find_spec diff
    refine ⟨j,hj,?_,hw,erste_wahl f offen u v x y j hz hw⟩
    intro i hi
    by_contra hn
    exact hi.not_ge (Nat.find_min' diff ⟨hi.trans hj,hn⟩)
  · exact Or.inl hz

end Bilder

section Vorgeschichte

/-- Wenn immer gewechselt wird, reicht das gespeicherte vorige
Ziel für eine perfekte Zuordnung. Entsprechendes gilt, wenn
immer wiederholt wird. Beide Regeln ignorieren das neue Bild. -/
theorem vorhersagbar (alt neu : Bool) :
    (alt ≠ neu → befehl (!alt) = befehl neu) ∧
    (alt = neu → befehl alt = befehl neu) := by
  cases alt <;> cases neu <;> decide

def treffer (folge : List Taste) (ziel : Bool) : ℕ :=
  if folge = befehl ziel then 1 else 0

theorem hoechstens_einer (folge : List Taste) :
    treffer folge false + treffer folge true ≤ 1 := by
  unfold treffer
  have h := verschieden false true (by decide)
  split <;> split <;> simp_all

/-- Bei je einer Wiederholung und einem Wechsel nach exakt derselben
Vorgeschichte kann eine deterministische Regel allein aus dem alten
Ziel höchstens zwei der vier vollständigen Eingaben treffen. -/
theorem gekreuzt (strategie : Bool → List Taste) :
    treffer (strategie false) false + treffer (strategie false) true +
    treffer (strategie true) false + treffer (strategie true) true ≤ 2 := by
  have := hoechstens_einer (strategie false)
  have := hoechstens_einer (strategie true)
  omega

/-- In der Reihenfolge von H223 stehen false für contents und
true für location. Die Strategie darf hier sogar die Gruppe
18 bis 21 von 22 bis 25 unterscheiden. Innerhalb der Gruppe darf
sie neben dieser Information nur vom ersten Ziel abhängen. -/
def gruppe (strategie : Bool → List Taste) :=
  treffer (strategie true) false + treffer (strategie false) true +
  treffer (strategie false) false + treffer (strategie true) true

theorem acht (vorn hinten : Bool → List Taste) :
    gruppe vorn + gruppe hinten ≤ 4 := by
  have hv := gekreuzt vorn
  have hh := gekreuzt hinten
  unfold gruppe
  omega

/-- Alle vier Wiederholungen enthalten „again“, alle vier Wechsel
kommen ohne dieses Wort aus. Falls sich allein dieses Merkmal aus
den Pixeln gewinnen ließe, genügte es mit dem ersten Ziel für
den richtigen Sollbefehl. Das ist eine alternative Erklärung für
Erfolge und keine Aussage über einen vorhandenen Wortleser. -/
def ein_bit (alt wiederholung : Bool) :=
  befehl (if wiederholung then alt else !alt)

theorem hinweis (alt neu wiederholung : Bool) (h : wiederholung = true ↔ alt = neu) :
    ein_bit alt wiederholung = befehl neu := by
  cases alt <;> cases neu <;> cases wiederholung <;> simp_all [ein_bit]

end Vorgeschichte

section Sichtbarkeit

/-- Die Prüfung ordnet eine Zeile an ihrer tatsächlichen Position
einer der zwei unterscheidbaren Referenzen zu. none steht für keine
passende Zeile. Die Position r ist die erwartete neue Ergebniszeile
der zweiten Einsendung. Vorher und nachher beziehen sich auf das
letzte eigene Enter. -/
abbrev Bild := ℕ → Option Bool

def sichtbar (bild : Bild) (ziel : Bool) := ∃ i, bild i = some ziel

def frisch (tasten : List Taste) (ziel : Bool) (r : ℕ) (vor nach : Bild) :=
  tasten = befehl ziel ∧ vor r ≠ some ziel ∧ nach r = some ziel

theorem genau_ein_enter (tasten : List Taste) (ziel : Bool) (r : ℕ) (vor nach : Bild)
    (h : frisch tasten ziel r vor nach) :
    tasten.count enter = 1 ∧ tasten.getLast? = some enter ∧ vor r ≠ nach r := by
  obtain ⟨eq,hv,hn⟩ := h
  rw [eq,hn]
  cases ziel <;> simp [befehl,hv]

/-- Bleibt als einzige bekannte Zeile die alte Referenz stehen,
akzeptiert eine Prüfung auf bloße Sichtbarkeit genau die Wiederholung.
Selbst die komplette Befehlsfolge genügt ohne eine veränderte
Ergebniszeile nicht für den Nachweis einer frischen Wirkung. -/
theorem alt_bleibt (bild : Bild) (alt ziel : Bool) (r : ℕ)
    (da : sichtbar bild alt) (einzig : ∀ i t, bild i = some t → t = alt) :
    (sichtbar bild ziel ↔ ziel = alt) ∧ ¬ frisch (befehl ziel) ziel r bild bild := by
  constructor
  · constructor
    · rintro ⟨i,hi⟩
      exact einzig i ziel hi
    · rintro rfl
      exact da
  · exact fun h => h.2.1 h.2.2

/-- Eine alte passende Zeile darf erhalten bleiben. Steht die
gleiche Referenz nach Enter zusätzlich an einer vorher freien
Position, ist auch die wiederholte Ausgabe dort neu. -/
theorem wiederholt (ziel : Bool) (alt neu : ℕ) (vor nach : Bild)
    (alt_da : vor alt = some ziel) (bleibt : nach alt = some ziel)
    (leer : vor neu = none) (ergebnis : nach neu = some ziel) :
    alt ≠ neu ∧ sichtbar vor ziel ∧ sichtbar nach ziel ∧
      frisch (befehl ziel) ziel neu vor nach := by
  have anders : alt ≠ neu := by
    rintro rfl
    simp [leer] at alt_da
  exact ⟨anders,⟨alt,alt_da⟩,⟨alt,bleibt⟩,rfl,by simp [leer],ergebnis⟩

/-- Unter der extern zu prüfenden Annahme eines festen Zeilenrasters
ohne Verschieben oder Fremdeingriff bleiben alle Positionen außerhalb
der von Enter erzeugten Zeilen unverändert. Damit kann die geprüfte
Position bei frischem Treffer nur zur neuen Ausgabe gehören. -/
theorem zuordnung (tasten : List Taste) (ziel : Bool) (r : ℕ) (vor nach : Bild)
    (neu : Finset ℕ) (ruhig : ∀ i ∉ neu, nach i = vor i)
    (h : frisch tasten ziel r vor nach) : r ∈ neu ∧ nach r = some ziel := by
  refine ⟨?_,h.2.2⟩
  exact by_contra fun hr => h.2.1 ((ruhig r hr).symm.trans h.2.2)

/-- Die sichtbare Änderung an einer festen Position allein schließt
ein Verrutschen einer früheren Zeile nicht aus. Ein Gegenbeispiel
verschiebt die einzige alte Ausgabe um eine Zeile nach oben. -/
theorem verschoben (ziel : Bool) :
    ∃ vor nach : Bild, (∀ i, nach i = vor (i+1)) ∧
      sichtbar vor ziel ∧ frisch (befehl ziel) ziel 0 vor nach := by
  let vor : Bild := fun i => if i = 1 then some ziel else none
  exact ⟨vor,fun i => vor (i+1),fun _ => rfl,⟨1,rfl⟩,rfl,by simp [vor],rfl⟩

end Sichtbarkeit

end Research.FollowTask
