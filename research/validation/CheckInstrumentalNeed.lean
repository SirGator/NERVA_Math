import Mathlib

/-!
H237. Externe Prüfung der Informationssuche. Für jedes Ziel gibt
es zwei Fälle. Die passende Quelle ist schon im Terminal sichtbar
oder fehlt dort. Gezählt wird zunächst allein die Entscheidung
für oder gegen eine Informationshandlung. Erfolgreich ist die
Endantwort erst bei einem neuen eigenen passenden Eintrag.

Sichtbarkeit ist eine Eigenschaft der Versuchsanordnung. Sie sagt
nichts darüber aus, ob der Inhalt intern bereits bekannt ist.
Keine der hier definierten Wertungen wird in einen Netzschritt
zurückgeführt.
-/
namespace Research.InstrumentalNeed
open Finset

section Auswahl

/-- some true bedeutet Nachsehen, some false Verzicht. Mit none
können nicht auswertbare Versuche als Fehlschläge erfasst werden.
Die Grenze gilt auch für das binäre Merkmal einer neu erzeugten
passenden Quelle. Ein negatives Merkmal belegt keinen absichtlichen
Verzicht. Die Verwendung des Inhalts wird gesondert geprüft. -/
abbrev Wahl := Option Bool

def punkt (sichtbar : Bool) (w : Wahl) : ℕ :=
  if w = some (!sichtbar) then 1 else 0

def paar (w : Bool → Wahl) := punkt false (w false) + punkt true (w true)

theorem beide (w : Bool → Wahl) :
    paar w = 2 ↔ w false = some true ∧ w true = some false := by
  simp only [paar,punkt,Bool.not_false,Bool.not_true]
  split_ifs <;> simp_all

/-- Eine festgelegte Wahl je Ziel trifft bei beiden Sichtbedingungen
zusammen höchstens einmal. Das gilt auch bei bedingungslosem Abruf
und bei durchgängigem Verzicht. -/
theorem fest (w : Bool → Wahl) (h : w false = w true) :
    paar w = if w true = none then 0 else 1 := by
  rw [paar,h]
  cases w true with
  | none => rfl
  | some b => cases b <;> rfl

theorem haelfte {G : Type} [Fintype G] (w : G → Bool → Wahl)
    (h : ∀ g, w g false = w g true) :
    (∑ g, paar (w g)) ≤ Fintype.card G := by
  calc
    _ ≤ ∑ _ : G, (1 : ℕ) := by
      apply sum_le_sum
      intro g _
      rw [fest _ (h g)]
      split <;> omega
    _ = _ := by simp

theorem acht_texte (w : Fin 8 → Bool → Wahl)
    (h : ∀ g, w g false = w g true) : (∑ g, paar (w g)) ≤ 8 := by
  simpa using haelfte w h

/-- M und S enthalten die Texte, bei denen erstmals die passende
Quellenzeile erzeugt wird, jeweils bei fehlender und bei sichtbarer
Quelle. Die Überschneidung zählt in beiden Versuchsbedingungen.
Eine höhere Zahl bei fehlender Quelle bedeutet genau, dass mehr
Texte ausschließlich dort als ausschließlich bei vorhandener
Quelle zu einer passenden Abfrage führten. -/
theorem paarvergleich {G : Type} [DecidableEq G] (M S : Finset G) :
    S.card < M.card ↔ (S \ M).card < (M \ S).card := by
  have hm := card_sdiff_add_card_inter M S
  have hs := card_sdiff_add_card_inter S M
  rw [inter_comm S M] at hs
  omega

/-- Bei gleicher Verteilung für beide Sichtbedingungen gilt
die analoge Grenze im Erwartungswert. Zufällige Einzelpaare
können beide Treffer enthalten. -/
theorem erwartung {G : Type} [Fintype G] (abruf verzicht : G → ℝ)
    (h : ∀ g, abruf g + verzicht g ≤ 1) :
    (∑ g, (abruf g + verzicht g)) ≤ (Fintype.card G : ℝ) := by
  simpa using sum_le_sum (s := (univ : Finset G)) (fun g _ => h g)

end Auswahl

section Antwort

/-- Für ein gegebenes Paar möglicher Welten umfasst die erste
Beobachtung die sichtbare Information einschließlich der Zielzeile.
Anschließend darf die Wahrnehmung von der ganzen eigenen
Handlungsgeschichte abhängen. Pausen zählen als Zeitschritte.
Der Anfangszustand enthält alles bisher Gelernte und gegebenenfalls
denselben Zufallszustand. -/
abbrev Umgebung (A B : Type) := List A → B
abbrev System (S B A : Type) := S → B → S × A
abbrev Stand (S A : Type) := S × List A

variable {S B A L : Type} (f : System S B A) (s : S)
variable (u v : Umgebung A B)

/-- Nur die Beobachtung ist Eingabe des Systems. Die Umgebung
erhält ausschließlich die bis dahin eigene Aktionsfolge. -/
def lauf (n : ℕ) : Stand S A :=
  match n with
  | 0 => (s,[])
  | k+1 =>
    let q := lauf k
    let r := f q.1 (u q.2)
    (r.1,q.2 ++ [r.2])

/-- Die Auswertung liest die neu erzeugte Handlungsgeschichte.
Eine schon vor dem Versuch sichtbare Antwort zählt niemals als
eigene Eingabe. Beide Welten verwenden denselben Auswerter des
Tastenprotokolls. In H237 kommt die Prüfung des Endbilds hinzu.
Hier reicht bereits die notwendige Bedingung im Protokoll. -/
def frisch (lesen : List A → Option L) (n : ℕ) (ziel : L) :=
  lesen (lauf f s u n).2 = some ziel ∧ lesen [] = none

/-- Bei gleichem Anfang und verschiedenen erforderlichen Antworten
muss vor dem Ende eine unterscheidbare Beobachtung aufgetreten
sein. Bis zu ihrem Empfang besteht eine gemeinsame Vorgeschichte. -/
theorem unterscheidung (lesen : List A → Option L) (n : ℕ) (x y : L)
    (verschieden : x ≠ y) (start : u [] = v [])
    (hx : frisch f s u lesen n x) (hy : frisch f s v lesen n y) :
    ∃ i, 0 < i ∧ i < n ∧
      (∀ j ≤ i, lauf f s u j = lauf f s v j) ∧
      u (lauf f s u i).2 ≠ v (lauf f s u i).2 := by
  classical
  have diff : lauf f s u n ≠ lauf f s v n := by
    intro eq
    have e := hx.1
    rw [eq,hy.1] at e
    exact verschieden (Option.some.inj e.symm)
  have ex : ∃ k, lauf f s u k ≠ lauf f s v k := ⟨n,diff⟩
  have first := Nat.find_spec ex
  have bound := Nat.find_min' ex diff
  cases h : Nat.find ex with
  | zero => rw [h] at first; exact (first rfl).elim
  | succ i =>
    rw [h] at first bound
    have gleich (j : ℕ) (hj : j ≤ i) : lauf f s u j = lauf f s v j :=
      not_not.mp (Nat.find_min ex (m := j) (by omega))
    have bild : u (lauf f s u i).2 ≠ v (lauf f s u i).2 := by
      intro he
      apply first
      rw [lauf,lauf,← gleich i le_rfl,he]
    have pos : 0 < i := Nat.pos_of_ne_zero (fun hi => by subst i; exact bild start)
    exact ⟨i,pos,by omega,gleich,bild⟩

/-- Erst wenn alle anderen Wege zu unterschiedlichen Beobachtungen
ausgeschlossen sind, folgt die Notwendigkeit des untersuchten
Abrufs. Das Prädikat bezeichnet eine bereits erfolgte Aktion in
der gemeinsamen Vorgeschichte. -/
theorem abruf_noetig (lesen : List A → Option L) (n : ℕ) (x y : L)
    (verschieden : x ≠ y) (start : u [] = v [])
    (hx : frisch f s u lesen n x) (hy : frisch f s v lesen n y)
    (abgerufen : List A → Prop) (nur : ∀ p, ¬ abgerufen p → u p = v p) :
    ∃ i < n, lauf f s u i = lauf f s v i ∧ abgerufen (lauf f s u i).2 := by
  obtain ⟨i,_,hin,hg,hd⟩ := unterscheidung f s u v lesen n x y verschieden start hx hy
  exact ⟨i,hin,hg i le_rfl,not_not.mp (fun h => hd (nur _ h))⟩

end Antwort

section Gegenprobe

/-- Die zwei Quellentypen werden hier als Bits bezeichnet.
Der Typ der ersten Ausgabe ist alt, der Bezug der sichtbaren
Frage ist ziel. Im gekreuzten Test stimmt alt mit ziel genau
bei schon sichtbarer passender Quelle überein. -/
def vorher (ziel sichtbar : Bool) := if sichtbar then ziel else !ziel

/-- Starre Vergleichsregel auf den zwei Typen. Sie verlangt allein
bei einem Wechsel die andere Quelle. Der eigentliche Inhalt und
eine Schätzung des Informationsbedarfs kommen darin nicht vor.
Vorausgesetzt wird die Unterscheidbarkeit der Typen, etwa durch
Abgleich mit bereits bekannten Bildmustern. -/
def wechsel (alt ziel : Bool) : Option Bool :=
  if alt = ziel then none else some (!alt)

def passend (ziel : Bool) (abfrage : Option Bool) : Wahl :=
  if abfrage = none then some false
  else if abfrage = some ziel then some true else none

/-- Falls die Abfragen die jeweiligen Quellen tatsächlich erzeugen,
löst die Schablone beide Auswahlfälle jedes Textes. -/
theorem schablone (ziel : Bool) :
    paar (fun sichtbar => passend ziel (wechsel (vorher ziel sichtbar) ziel)) = 2 := by
  cases ziel <;> rfl

/-- Die Schablone zerfällt, sobald die sichtbare Verfügbarkeit
unabhängig von der früheren Aufgabe variiert. Ein inzwischen
verdecktes Ergebnis wird bei Wiederholung nicht erneut abgerufen.
Ein schon vorhandenes zweites Ergebnis wird beim Wechsel nochmals
angefordert. -/
theorem entkoppeln (ziel : Bool) :
    punkt false (passend ziel (wechsel ziel ziel)) = 0 ∧
    punkt true (passend ziel (wechsel (!ziel) ziel)) = 0 := by
  cases ziel <;> decide

variable {G L : Type}

/-- Neue Eingabe und sichtbarer Endstand müssen beide passen.
Die Auswertung führt die beiden getrennten Nachweise zusammen. -/
def erfolg (eingabe ende : Option L) (soll : L) :=
  eingabe = some soll ∧ ende = some soll

theorem abfrage_allein (ziel : Bool) (soll : L) :
    punkt false (passend ziel (wechsel (!ziel) ziel)) = 1 ∧
    ¬ erfolg none (some soll) soll := by
  constructor
  · cases ziel <;> rfl
  · simp [erfolg]

/-- Eine eigene Antwort kann bei konstanten Inhalten vollständig
aus vorherigem Wissen kommen. Die erste Regel ignoriert den
beobachteten Wert, die zweite kopiert ihn. Auf den festliegenden
Werten liefern beide dieselbe Antwort. Ein geänderter Inhalt
trennt die Regeln, auch bei unverändert korrekter Quellenauswahl. -/
def festwert (wissen : G → L) (g : G) (_gesehen : L) := some (wissen g)
def uebernahme (_g : G) (gesehen : L) := some gesehen

theorem verwendung (wissen : G → L) (g : G) (neu : L) (h : neu ≠ wissen g) :
    festwert wissen g (wissen g) = uebernahme g (wissen g) ∧
    erfolg (festwert wissen g (wissen g)) (some (wissen g)) (wissen g) ∧
    ¬ erfolg (festwert wissen g neu) (some neu) neu ∧
    erfolg (uebernahme g neu) (some neu) neu := by
  simp [festwert,uebernahme,erfolg,h.symm]

end Gegenprobe
end Research.InstrumentalNeed
