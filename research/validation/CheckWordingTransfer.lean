import Mathlib

/-!
H271 und EFR2. Eine Liste bleibt innerhalb eines Vergleichs fest.
false und true bezeichnen zwei verschiedene Solltasten. none umfasst
Schweigen und alle übrigen Antworten. Bei gleichem Sollzeichen gibt
es keinen Widerspruch, die Paarschranke gilt dann nicht.

Zur Beobachtung gehört die gesamte für den betrachteten Leser nutzbare
Vorgeschichte. Ein zusätzlicher erkennbarer Zustand, Versuchszähler oder
anderer Eingang kann die vorausgesetzte Gleichheit aufheben.
-/
namespace Research.WordingTransfer

abbrev Taste := Option Bool

def punkt (a : Taste) (ziel : Bool) : ℕ := if a = some ziel then 1 else 0

theorem hoechstens_eins (a : Taste) : punkt a false + punkt a true ≤ 1 := by
  cases a with
  | none => decide
  | some z => cases z <;> decide

section Replik

variable {X S : Type}

/-- Auch beliebig viele Kopien derselben Messung schließen die
Informationslücke nicht. Der Leser darf die ganze Folge auswerten. -/
theorem kopien (n : ℕ) (f : List X → Taste) {a b : X} (h : a = b) :
    punkt (f (List.replicate n a)) false + punkt (f (List.replicate n b)) true ≤ 1 := by
  rw [h]
  exact hoechstens_eins _

/-- Auch bei zwischenzeitlicher Zustandsänderung gilt die Schranke
pro gemeinsamem Schritt, wenn beide Verläufe gleich beginnen und die
Eingaben übereinstimmen. Ein getrennter Lernverlauf ist nicht erfasst. -/
def zaehle (update : S → X → S) (lesen : S → X → Taste) (ziel : Bool) :
    S → List X → ℕ
  | _, [] => 0
  | s, x::xs => punkt (lesen s x) ziel + zaehle update lesen ziel (update s x) xs

theorem verlauf (update : S → X → S) (lesen : S → X → Taste)
    {links rechts : List X} {s t : S} (gleich : links = rechts) (start : s = t) :
    zaehle update lesen false s links + zaehle update lesen true t rechts ≤ links.length := by
  subst rechts
  subst t
  induction links generalizing s with
  | nil => simp [zaehle]
  | cons x xs ih =>
    simp only [zaehle,List.length_cons]
    have he := hoechstens_eins (lesen s x)
    have hi := ih (s := update s x)
    omega

end Replik

section Zufall

/- Eine Beobachtungsklasse besitzt a Vorkommen mit der ersten Taste
als Ziel und b Vorkommen mit der zweiten. Die Verteilung der Ausgabe
darf von der Klasse abhängen, aber innerhalb derselben Klasse nicht
vom verborgenen Ziel. Abhängigkeit zwischen Ziehungen ist erlaubt. -/

theorem erwartung {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (wahl : u+v ≤ 1) :
    a*u + b*v ≤ max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    linarith [mul_le_mul_of_nonneg_right h hu, mul_le_mul_of_nonneg_left wahl hb]
  · rw [max_eq_left h]
    linarith [mul_le_mul_of_nonneg_right h hv, mul_le_mul_of_nonneg_left wahl ha]

/-- n gleiche Wiederholungen je Ziel. Die Randwahrscheinlichkeiten
dürfen je Versuch verschieden sein, müssen aber paarweise für beide
Ziele gelten. Die Schranke betrifft den Erwartungswert von 2n Versuchen. -/
theorem wiederholt (n : ℕ) (p q : Fin n → ℝ) (h : ∀ i, p i + q i ≤ 1) :
    (∑ i, p i) + (∑ i, q i) ≤ n := by
  rw [← Finset.sum_add_distrib]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

variable {I : Type} [Fintype I]

/-- Klassenweise scharfe Obergrenze für beliebige Gewichtungen.
Die erreichende Regel kennt die Häufigkeiten im Auswertungssatz.
Sie ist eine mathematische Obergrenze ohne Übertragungsgarantie. -/
theorem klassen (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∀ p q : I → ℝ, (∀ i, 0 ≤ p i ∧ 0 ≤ q i ∧ p i + q i ≤ 1) →
      (∑ i, (a i*p i + b i*q i)) ≤ ∑ i, max (a i) (b i)) ∧
    ∃ f : I → Bool, (∑ i, if f i then b i else a i) = ∑ i, max (a i) (b i) := by
  constructor
  · intro p q h
    exact Finset.sum_le_sum fun i _ =>
      erwartung (ha i) (hb i) (h i).1 (h i).2.1 (h i).2.2
  · refine ⟨fun i => decide (a i ≤ b i),Finset.sum_congr rfl ?_⟩
    intro i _
    rcases le_or_gt (a i) (b i) with h | h
    · simp [h]
    · simp [h.not_ge,max_eq_left h.le]

/-- Beim Zusammenlegen zweier Klassen geht genau dann erreichbare
Treffermasse verloren, wenn beide strikte Mehrheiten gegensätzlich sind. -/
theorem zusammen (a b c d : ℝ) :
    max (a+c) (b+d) < max a b + max c d ↔
      (a < b ∧ d < c) ∨ (b < a ∧ c < d) := by
  rw [max_lt_iff]
  rcases le_total a b with h | h <;> rcases le_total c d with k | k
  · rw [max_eq_right h,max_eq_right k]
    grind
  · rw [max_eq_right h,max_eq_left k]
    grind
  · rw [max_eq_left h,max_eq_right k]
    grind
  · rw [max_eq_left h,max_eq_left k]
    grind

end Zufall

section Kreuz

/- Ein vollständiges Kreuz. a und b gehören zur bekannten Formulierung,
c und d zur neuen. Bei a und c ist die erste Taste richtig, bei b und d
die zweite. Innerhalb jeder Formulierung sind beide Signale verschieden.
Die beiden Diagonalen testen Kollisionen mit dem jeweils anderen Ziel. -/

variable {X : Type} [DecidableEq X]

def konflikt (x y : X) : ℕ := if x = y then 1 else 0

def vier (f : X → Taste) (a b c d : X) :=
  punkt (f a) false + punkt (f b) true + punkt (f c) false + punkt (f d) true

private theorem diagonal (f : X → Taste) (a d : X) :
    punkt (f a) false + punkt (f d) true + konflikt a d ≤ 2 := by
  by_cases eq : a = d
  · subst d
    simpa [konflikt] using hoechstens_eins (f a)
  · simp only [konflikt,eq,↓reduceIte,punkt]
    split_ifs <;> decide

theorem schranke (f : X → Taste) (a b c d : X) :
    vier f a b c d + konflikt a d + konflikt c b ≤ 4 := by
  have hl := diagonal f a d
  have hr := diagonal f c b
  unfold vier
  omega

/-- Eine Auslese, die beide alten Fälle richtig behält, kann genau
vier abzüglich der beiden Zielkollisionen erreichen. Die Umkehrbarkeit
im neuen Paar allein stellt keine gemeinsame Trennbarkeit sicher. -/
theorem scharf {a b c d : X} (alt : a ≠ b) (neu : c ≠ d) :
    ∃ f : X → Taste, f a = some false ∧ f b = some true ∧
      vier f a b c d + konflikt a d + konflikt c b = 4 := by
  let f : X → Taste := fun x =>
    if x = a then some false else if x = b then some true else some (decide (x = d))
  have fa : f a = some false := by simp [f]
  have fb : f b = some true := by simp [f,Ne.symm alt]
  have fc : punkt (f c) false + konflikt c b = 1 := by
    by_cases h : c = b
    · simp [h,fb,konflikt,punkt]
    · simp [f,h,neu,konflikt,punkt]
  have fd : punkt (f d) true + konflikt a d = 1 := by
    by_cases h : a = d
    · simp [← h,fa,konflikt,punkt]
    · simp [f,h,Ne.symm h,konflikt,punkt]
  refine ⟨f,fa,fb,?_⟩
  rw [vier,fa,fb]
  have a1 : punkt (some false) false = 1 := rfl
  have b1 : punkt (some true) true = 1 := rfl
  omega

end Kreuz

section Gast

/- H271. Für jede der vier Wortfolgen und beide Listen kommt jede der
beiden Solltasten genau einmal vor. Im Paar wird nach Solltaste und
nicht nach zeitlicher Reihenfolge indiziert. -/

abbrev Paar := Fin 4 × Bool

variable {X : Type} [DecidableEq X]

def paartreffer (beobachtung : Paar → Bool → X) (f : X → Taste) (p : Paar) :=
  punkt (f (beobachtung p false)) false + punkt (f (beobachtung p true)) true

/-- Jede ununterscheidbare Paarung kostet mindestens einen möglichen
Treffer. Gruppenunterschiede müssen für den Leser sichtbar sein. Wird
nur die erste Entscheidung untersucht, gilt die Aussage zunächst nur
für diese Entscheidung. Ein späterer Blick kann die Eingaben trennen. -/
theorem sechzehn (beobachtung : Paar → Bool → X) (f : X → Taste) :
    (∑ p, paartreffer beobachtung f p) +
    (Finset.univ.filter fun p => beobachtung p false = beobachtung p true).card ≤ 16 := by
  have h : (∑ p, (paartreffer beobachtung f p +
      konflikt (beobachtung p false) (beobachtung p true))) ≤ ∑ _ : Paar, (2:ℕ) :=
    Finset.sum_le_sum (fun p _ => diagonal f _ _)
  simpa [Finset.sum_add_distrib,konflikt,← Finset.sum_filter,Paar] using h

theorem acht (beobachtung : Paar → Bool → X) (f : X → Taste)
    (h : ∀ p, beobachtung p false = beobachtung p true) :
    (∑ p, paartreffer beobachtung f p) ≤ 8 := by
  have b := sechzehn beobachtung f
  have k : (Finset.univ.filter fun p => beobachtung p false = beobachtung p true).card = 8 := by
    simp [h,Paar]
  omega

/-- Die Abfolge A,B,B,A könnte bei einem verfügbaren Index allein die
wiederholte Sollfolge y,x,y,x erzeugen. Das Beispiel nimmt keine
Verfügbarkeit eines solchen Index im wirklichen Versuch an. true
bezeichnet y. Für die erste Liste ist die A-Antwort y, für die zweite x. -/
def zweiteListe (i : Fin 4) := decide (2 ≤ i.val)
def frageB (i : Fin 4) := decide (i.val = 1 ∨ i.val = 2)

theorem indexleck : ∀ i : Fin 4,
    decide (i.val % 2 = 0) = (zweiteListe i == frageB i) := by
  decide

end Gast

section Ausfall

/- Der bevorzugte Fragetyp wird vor der Messung festgelegt. Die vier
Werte sind Leistungsverluste. Ein positiver Kontrast kann auch aus
einer überproportionalen Wirkung der Kontrolle auf die andere Frage
entstehen. Die Rollen dürfen daher nicht nachträglich getauscht werden. -/

def selektiv (bevorzugt anders kontrolleB kontrolleA : ℝ) :=
  (bevorzugt-anders) - (kontrolleB-kontrolleA)

theorem rollenwechsel (p a u v : ℝ) :
    selektiv a p v u = -selektiv p a u v := by
  unfold selektiv
  ring

theorem gleiche_wirkung (p u v : ℝ) :
    0 < selektiv p p u v ↔ u < v := by
  unfold selektiv
  constructor <;> intro h <;> linarith

/-- Nur der Unterschied der Änderungen beider bereinigter Verluste
bestimmt die Änderung des Kontrasts zwischen zwei Wortstellungen. -/
theorem vergleich (p a u v p' a' u' v' : ℝ) :
    selektiv p' a' u' v' - selektiv p a u v =
      ((p'-u')-(p-u)) - ((a'-v')-(a-v)) := by
  unfold selektiv
  ring

end Ausfall

section Beispiel

/- Zwei Gruppen. Bei bekannten Formulierungen signalisiert die erste
Gruppe nur das erste Ziel und die zweite nur das zweite. Ein Wechsel
der Wortfolge vertauscht beide Signale. Die reine Bildunterscheidung
und ein selektiver Ausfall auf den bekannten Fällen bleiben erhalten. -/

def signal (neu ziel : Bool) : Bool × Bool :=
  if neu == ziel then (true,false) else (false,true)

def lesen (x : Bool × Bool) : Taste :=
  if x.1 then some false else if x.2 then some true else none

def sperre (x : Bool × Bool) : Bool × Bool := (false,x.2)

theorem umkehr :
    (∀ neu, signal neu false ≠ signal neu true) ∧
    (∀ ziel, lesen (signal false ziel) = some ziel) ∧
    lesen (sperre (signal false false)) = none ∧
    lesen (sperre (signal false true)) = some true ∧
    (∀ ziel, lesen (signal true ziel) = some (!ziel)) := by
  decide

theorem auch_anderer_leser (f : Bool × Bool → Taste) :
    vier f (signal false false) (signal false true)
      (signal true false) (signal true true) ≤ 2 := by
  have h := schranke f (signal false false) (signal false true)
    (signal true false) (signal true true)
  have x : konflikt (signal false false) (signal true true) = 1 := rfl
  have y : konflikt (signal true false) (signal false true) = 1 := rfl
  omega

end Beispiel
end Research.WordingTransfer
