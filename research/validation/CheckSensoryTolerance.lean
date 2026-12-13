import Mathlib

/-!
H275 und H276 · Erfahrungsschranke einer einzelnen Vorhersagezelle.

Ein Paar enthält die Rohaktivität dieser Zelle und die vom optischen
Weg erkannte passende Wirkung im nächsten Bild. Die zeitliche Paarung
ist Voraussetzung. Insbesondere gehört kein nachträgliches Urteil über
die richtige Taste zu den Eingängen. Die Prüfung betrifft nur die
Weiterleitung des rohen Vorschlags vor Vereinigung mit anderen Bahnen.
-/
namespace Research.SensoryTolerance

structure Paar where
  aktiv : ℕ
  erregend : ℕ
  roh : Bool
  folgebild : Bool

def abstand (p : Paar) := p.aktiv - p.erregend
def bestaetigt (p : Paar) := p.roh && p.folgebild

/-- Die Anzahl gespeicherter Werte unterscheidet eine echte Null
von einer bislang fehlenden Bestätigung. -/
inductive Speicher where
  | leer
  | einer (a : ℕ)
  | zwei (a b : ℕ)
  deriving DecidableEq

def eintragen (s : Speicher) (d : ℕ) : Speicher :=
  match s with
  | .leer => .einer d
  | .einer a => .zwei (max a d) (min a d)
  | .zwei a b => .zwei (max a d) (max b (min a d))

def schritt (s : Speicher) (p : Paar) : Speicher :=
  if bestaetigt p then eintragen s (abstand p) else s

theorem unveraendert (s : Speicher) (p : Paar)
    (h : p.roh = false ∨ p.folgebild = false) : schritt s p = s := by
  rcases h with hp | hp <;> simp [schritt,bestaetigt,hp]

def geordnet : Speicher → Prop
  | .zwei a b => b ≤ a
  | _ => True

def erster (s : Speicher) (t : ℕ) : Prop :=
  match s with
  | .leer => False
  | .einer a | .zwei a _ => t ≤ a

def zweiter (s : Speicher) (t : ℕ) : Prop :=
  match s with
  | .zwei _ b => t ≤ b
  | _ => False

theorem einfuegen {s : Speicher} (h : geordnet s) (d t : ℕ) :
    geordnet (eintragen s d) ∧
    (erster (eintragen s d) t ↔ erster s t ∨ t ≤ d) ∧
    (zweiter (eintragen s d) t ↔ zweiter s t ∨ (erster s t ∧ t ≤ d)) := by
  cases s <;> simp [eintragen,geordnet,erster,zweiter] at h ⊢
  omega

def lauf (xs : List Paar) := xs.foldl schritt .leer

/-- Die Zählung dient dem Beweis. Im Speicher stehen nur die zwei Werte. -/
def belege (xs : List Paar) (t : ℕ) :=
  xs.countP fun p => bestaetigt p && decide (t ≤ abstand p)

theorem anhaengen (xs : List Paar) (p : Paar) (t : ℕ) :
    belege (xs ++ [p]) t = belege xs t +
      if bestaetigt p = true ∧ t ≤ abstand p then 1 else 0 := by
  simp [belege,List.countP_append,List.countP_cons]

/-- Beide Ordnungsstatistiken für jede bisherige Bildfolge. Gleiche
Beobachtungen an verschiedenen Zeitpunkten zählen mit Vielfachheit. -/
theorem rang (xs : List Paar) (t : ℕ) :
    geordnet (lauf xs) ∧
    (erster (lauf xs) t ↔ 1 ≤ belege xs t) ∧
    (zweiter (lauf xs) t ↔ 2 ≤ belege xs t) := by
  induction xs using List.reverseRecOn with
  | nil => simp [lauf,geordnet,erster,zweiter,belege]
  | append_singleton ys p ih =>
    have weiter : lauf (ys ++ [p]) = schritt (lauf ys) p := by
      simp [lauf,List.foldl_append]
    rw [weiter,anhaengen]
    cases hp : bestaetigt p with
    | false => simpa [schritt,hp] using ih
    | true =>
      have h := einfuegen ih.1 (abstand p) t
      simp only [schritt,hp,ite_true,h.2.1,h.2.2,ih.2.1,ih.2.2,true_and]
      refine ⟨h.1,?_⟩
      split <;> omega

/-- Vor zwei bestätigten Paaren lässt die Schranke jeden Rohvorschlag
passieren. Auch dann kann sie keinen neuen Vorschlag erzeugen. -/
def leitet (s : Speicher) (roh : Bool) (t : ℕ) : Prop :=
  roh = true ∧ match s with
    | .zwei _ b => t ≤ b
    | _ => True

theorem weiterleitung (xs : List Paar) (roh : Bool) (t : ℕ) :
    leitet (lauf xs) roh t ↔
      roh = true ∧ (belege xs 0 < 2 ∨ 2 ≤ belege xs t) := by
  have gefuellt := (rang xs 0).2.2
  have test := (rang xs t).2.2
  rw [← Nat.not_le,← gefuellt,← test]
  cases lauf xs <;> simp [leitet,zweiter]

/-- Der einzelne zusätzliche Ausreißer kann die Weiterleitung beim
Testwert t erst öffnen, wenn bereits genau ein so großer Wert vorlag.
Die Fallunterscheidung ist nur für eine vorher wirksame Schranke nötig. -/
theorem oeffnung (xs : List Paar) (p : Paar) (t : ℕ) (reif : 2 ≤ belege xs 0) :
    (¬ leitet (lauf xs) true t ∧ leitet (lauf (xs ++ [p])) true t) ↔
      belege xs t = 1 ∧ bestaetigt p = true ∧ t ≤ abstand p := by
  rw [weiterleitung,weiterleitung,anhaengen,anhaengen]
  cases hp : bestaetigt p <;> by_cases ht : t ≤ abstand p <;>
    simp [ht,not_lt.mpr reif] <;> omega

/-- Ist t größer als sämtliche bisherigen bestätigten Abstände, reicht
ein einzelner neuer Wert nicht. Zwei gleiche Bestätigungen genügen. -/
theorem ausreisser (xs : List Paar) (p : Paar) (t : ℕ)
    (reif : 2 ≤ belege xs 0) (neu : belege xs t = 0)
    (ja : bestaetigt p = true) (gross : t ≤ abstand p) :
    ¬ leitet (lauf (xs ++ [p])) true t ∧
      leitet (lauf ((xs ++ [p]) ++ [p])) true t := by
  simp only [weiterleitung,anhaengen,ja,gross,true_and,ite_true,Nat.zero_le]
  omega

/-- Nach zwei ausreichend großen Bestätigungen wird dieser Testwert
durch spätere kleinere Werte oder Widersprüche nie wieder gesperrt. -/
theorem bleibt (xs ys : List Paar) (t : ℕ) (h : 2 ≤ belege xs t) :
    leitet (lauf (xs ++ ys)) true t := by
  apply (weiterleitung _ _ _).mpr
  refine ⟨rfl,Or.inr ?_⟩
  unfold belege at *
  rw [List.countP_append]
  omega

section Unterbrechung

/- Das letzte Bild und die noch ausstehende Rohaktivität gehören zum
gespeicherten Zustand. Die optische Erkennung wird aus dem Übergang
berechnet. Erst danach wird die neue Rohaktivität vorgemerkt. -/
variable {Bild : Type}
variable (messung : Bild → ℕ × ℕ × Bool) (optik : Bild → Bild → Bool)

def paar (x y : Bild) : Paar :=
  ⟨(messung x).1,(messung x).2.1,(messung x).2.2,optik x y⟩

def takt (s : Speicher × Option Bild) (y : Bild) : Speicher × Option Bild :=
  match s.2 with
  | none => (s.1,some y)
  | some x => (schritt s.1 (paar messung optik x y),some y)

def paare (x : Option Bild) : List Bild → List Paar
  | [] => []
  | y :: ys =>
    match x with
    | none => paare (some y) ys
    | some alt => paar messung optik alt y :: paare (some y) ys

theorem folgebilder (s : Speicher) (alt : Option Bild) (xs : List Bild) :
    (xs.foldl (takt messung optik) (s,alt)).1 =
      (paare messung optik alt xs).foldl schritt s := by
  induction xs generalizing s alt with
  | nil => rfl
  | cons y ys ih =>
    cases alt <;> simp only [List.foldl_cons,takt,paare] <;> exact ih _ _

/-- Auch bei Teilung mitten in einer Folge bleibt das grenzüberschreitende
Paar erhalten. Das setzt dieselbe optische Übergangserkennung voraus. -/
theorem neustart (xs ys : List Bild) :
    let vorher := xs.foldl (takt messung optik) (.leer,none)
    (ys.foldl (takt messung optik) vorher).1 =
      lauf (paare messung optik none (xs ++ ys)) := by
  dsimp only [lauf]
  rw [← List.foldl_append,folgebilder]

/-- Konstruiert. Geht beim Neustart das letzte Bild verloren, fehlt
die zweite Bestätigung. Dann greift noch keine Grenze. -/
theorem verlorene_spur :
    let f := takt (fun _ : Unit => (1,1,true)) (fun _ _ => true)
    let s := [(),()].foldl f (.leer,none)
    ¬ leitet (f s ()).1 true 1 ∧ leitet (f (s.1,none) ()).1 true 1 := by
  simp [takt,schritt,bestaetigt,paar,abstand,eintragen,leitet]

end Unterbrechung

section Grenzen

/-- Ein Folgebild kann durch eine eigene, unpassende Taste entstehen.
Wird dieselbe Wirkung zweimal optisch erkannt, kann die Zelle sie nicht
von zwei sachlich passenden Wirkungen mit denselben Beobachtungen
unterscheiden. Das Beispiel nimmt keine gemessenen Fehlerzahlen an. -/
def wirkung (d : ℕ) : Paar := ⟨d+1,1,true,true⟩

theorem falsche_bestaetigung (d : ℕ) (h : 0 < d) :
    let s := lauf [wirkung 0, wirkung 0]
    ¬ leitet s true d ∧ ¬ leitet (schritt s (wirkung d)) true d ∧
      leitet (schritt (schritt s (wirkung d)) (wirkung d)) true d := by
  simp [lauf,wirkung,schritt,bestaetigt,eintragen,abstand,leitet,h.ne']

/-- Das aktive Defizit zerfällt in das vertraute Defizit und die
unvertrauten aktiven Muster. Beide Teilmengen müssen geschachtelt sein. -/
theorem zerlegung {aktiv vertraut erregend : ℕ}
    (h₁ : erregend ≤ vertraut) (h₂ : vertraut ≤ aktiv) :
    aktiv - erregend = (vertraut - erregend) + (aktiv - vertraut) := by
  omega

/-- Eine deterministische Auslese eines einzelnen Defizits kann
zwei entgegengesetzte Anforderungen genau bei verschiedenen Werten erfüllen. -/
theorem trennung (x y : ℕ) :
    (∃ f : ℕ → Bool, f x = true ∧ f y = false) ↔ x ≠ y := by
  constructor
  · rintro ⟨f,hx,hy⟩ rfl
    simp [hx] at hy
  · intro h
    exact ⟨fun n => decide (n = x),by simp,by simp [Ne.symm h]⟩

/-- Vorgegebene Werte der beiden p-Fälle bei vorhandener Rohaktivität.
Ein Leser allein des vertrauten Defizits erhält zweimal 3. Nach zwei
Bestätigungen trennt jeder zweite Höchstwert von 245 bis 1591. -/
theorem p_faelle (a b : ℕ) :
    (¬ ∃ f : ℕ → Bool, f 3 = true ∧ f 3 = false) ∧
    ((leitet (.zwei a b) true 245 ∧ ¬ leitet (.zwei a b) true 1592) ↔
      245 ≤ b ∧ b < 1592) ∧
    leitet (.zwei a 764) true 245 ∧ ¬ leitet (.zwei a 764) true 1592 := by
  rw [trennung]
  simp [leitet]

end Grenzen
end Research.SensoryTolerance
