import Mathlib

/-!
H277 · Zwei Stämme, zwei unabhängig wechselnde Stellen und zwei Fragen.

Ein Fall besteht aus Stamm (Bann oder Brianna), Frage (49 oder 50),
Anfang des letzten Namens (Xmint oder Ymint) und Ende des ersten
Namens (x oder y). Jeweils false bezeichnet die erste Möglichkeit.
Alle 16 Kombinationen werden genau einmal und gleich gewichtet gezählt.
Ein Wert none fasst Pausen, andere Tasten und nicht erreichte Fälle
zusammen. Die Aussagen betreffen eine festgelegte Auswertung.
-/
namespace Research.CrossedFolders

abbrev Fall := Bool × Bool × Bool × Bool
abbrev Wahl := Fall → Option Bool

def ziel (p : Fall) := if p.2.1 then p.2.2.2 else p.2.2.1
def punkt (f : Wahl) (p : Fall) : ℕ := if f p = some (ziel p) then 1 else 0
def gesamt (f : Wahl) : ℕ :=
  ∑ s : Bool, ∑ q : Bool, ∑ a : Bool, ∑ b : Bool, punkt f (s,q,a,b)

theorem punktgrenze (f : Wahl) (p : Fall) : punkt f p ≤ 1 := by
  unfold punkt
  split <;> decide

theorem voll (f : Wahl) :
    gesamt f ≤ 16 ∧ (gesamt f = 16 ↔ ∀ p, f p = some (ziel p)) := by
  have h (s q a b : Bool) := punktgrenze f (s,q,a,b)
  have recht (p : Fall) : f p = some (ziel p) ↔ punkt f p = 1 := by simp [punkt]
  have alle : ∀ s q a b : Bool, punkt f (s,q,a,b) ≤ 1 := h
  simp only [gesamt,Fintype.sum_bool,Prod.forall,Bool.forall_bool,recht] at alle ⊢
  omega

inductive Wechsel where
  | frage
  | anfang
  | ende

/-- Für jedes Merkmal gibt es pro Stamm genau zwei disjunkte Paare
mit entgegengesetztem Ziel. s wählt den Stamm, j das Paar, y die
Orientierung. Bei einem Fragewechsel müssen Anfang und Ende verschieden
sein. In allen Paaren wechselt nur die untersuchte Versuchsvariable. -/
def fall : Wechsel → Bool → Bool → Bool → Fall
  | .frage, s, j, y => (s, if j then !y else y, j, !j)
  | .anfang, s, j, y => (s,false,y,j)
  | .ende, s, j, y => (s,true,j,y)

theorem orientierung (w : Wechsel) (s j y : Bool) :
    ziel (fall w s j y) = y := by
  cases w <;> cases j <;> cases y <;> rfl

/-- Es zählt die richtige Änderung x nach y, nicht jede Differenz. -/
def passend (f : Wahl) (w : Wechsel) (s j : Bool) : ℕ :=
  if f (fall w s j false) = some false ∧ f (fall w s j true) = some true then 1 else 0

def richtigGewechselt (f : Wahl) (w : Wechsel) : ℕ :=
  ∑ s : Bool, ∑ j : Bool, passend f w s j

def paarpunkte (f : Wahl) (w : Wechsel) : ℕ :=
  ∑ s : Bool, ∑ j : Bool, ∑ y : Bool, punkt f (fall w s j y)

theorem paargrenze (f : Wahl) (w : Wechsel) :
    paarpunkte f w ≤ 4 + richtigGewechselt f w ∧ richtigGewechselt f w ≤ 4 := by
  have h (s j : Bool) :
      (∑ y : Bool, punkt f (fall w s j y)) ≤ 1 + passend f w s j ∧
      passend f w s j ≤ 1 := by
    simp only [Fintype.sum_bool,punkt,orientierung,passend]
    split_ifs <;> grind
  have alle := h
  simp only [paarpunkte,richtigGewechselt,Fintype.sum_bool,Bool.forall_bool] at alle ⊢
  omega

/-- Bei den beiden Stellen zerfallen die Fälle nach der Frage.
Für die Frage selbst bleiben acht Fälle mit gleichen Buchstaben
außerhalb der vier Konfliktpaare. -/
theorem aufteilung (f : Wahl) :
    gesamt f = paarpunkte f .anfang + paarpunkte f .ende ∧
    gesamt f = paarpunkte f .frage +
      ∑ s : Bool, ∑ q : Bool, ∑ y : Bool, punkt f (s,q,y,y) := by
  simp only [gesamt,paarpunkte,Fintype.sum_bool,fall,Bool.false_eq_true,ite_true,ite_false,
    Bool.not_true,Bool.not_false]
  omega

/-- Für 13 oder mehr Treffer braucht jede der drei Variablen
mindestens einen richtig beantworteten Einzelwechsel. -/
theorem einzelwechsel (f : Wahl) (w : Wechsel) :
    gesamt f ≤ 12 + richtigGewechselt f w := by
  obtain ⟨stellen,fragen⟩ := aufteilung f
  obtain ⟨ha,ma⟩ := paargrenze f .anfang
  obtain ⟨hb,mb⟩ := paargrenze f .ende
  have hq := (paargrenze f .frage).1
  have rest : (∑ s : Bool, ∑ q : Bool, ∑ y : Bool, punkt f (s,q,y,y)) ≤ 8 := by
    have h : ∀ s q y : Bool, punkt f (s,q,y,y) ≤ 1 :=
      fun s q y => punktgrenze f (s,q,y,y)
    simp only [Fintype.sum_bool,Bool.forall_bool] at h ⊢
    omega
  cases w <;> omega

/-- Nur Gleichheit in den vier entscheidenden Paaren ist nötig.
Die beiden Stämme dürfen völlig verschiedene Antworten auslösen. -/
def gleich {X : Type} (x : Fall → X) (w : Wechsel) : Prop :=
  ∀ s j, x (fall w s j false) = x (fall w s j true)

theorem kein_wechsel {f : Wahl} {w : Wechsel} (h : gleich f w) :
    richtigGewechselt f w = 0 := by
  unfold gleich at h
  have nichts (s j : Bool) : passend f w s j = 0 := by
    unfold passend
    rw [h s j]
    split <;> grind
  simp [richtigGewechselt,nichts]

theorem ausgeblendet {f : Wahl} {w : Wechsel} (h : gleich f w) : gesamt f ≤ 12 := by
  have g := einzelwechsel f w
  rwa [kein_wechsel h,Nat.add_zero] at g

theorem ohne_beide {f : Wahl} (a : gleich f .anfang) (b : gleich f .ende) :
    gesamt f ≤ 8 := by
  have ha := (paargrenze f .anfang).1
  have hb := (paargrenze f .ende).1
  rw [kein_wechsel a] at ha
  rw [kein_wechsel b] at hb
  rw [(aufteilung f).1]
  omega

/-- Auf den acht Fällen mit verschiedenen Buchstaben ist eine
frageunabhängige Antwort auf vier Treffer beschränkt. Umgekehrt
kann allein auf dieser Teilmenge die Frage mit dem Ende des ersten
Namens genügen. Der fehlende Buchstabe ist dort das Gegenteil. -/
theorem konflikt {f : Wahl} (h : gleich f .frage) :
    paarpunkte f .frage ≤ 4 ∧
    paarpunkte (fun p => some p.2.2.1) .frage = 4 ∧
    paarpunkte (fun p => some (if p.2.1 then p.2.2.2 else !p.2.2.2)) .frage = 8 := by
  have hg := (paargrenze f .frage).1
  rw [kein_wechsel h,Nat.add_zero] at hg
  refine ⟨hg,?_⟩
  simp only [paarpunkte,Fintype.sum_bool]
  decide

theorem nur_frage_und_stamm (f : Bool → Bool → Option Bool) :
    gesamt (fun p => f p.1 p.2.1) ≤ 8 :=
  ohne_beide (fun _ _ => rfl) (fun _ _ => rfl)

/-- Die Schranken sind scharf. Schon eine einzige Stelle erreicht
zwölf Treffer, nur die Frage oder eine konstante Taste erreicht acht.
Die richtige Zuordnung nutzt keinen Stamm. -/
theorem erreichbar :
    gesamt (fun p => some p.2.2.1) = 12 ∧
    gesamt (fun p => some p.2.2.2) = 12 ∧
    gesamt (fun p => some p.2.1) = 8 ∧
    gesamt (fun _ => some false) = 8 ∧
    gesamt (fun p => some (ziel p)) = 16 := by
  simp only [gesamt,Fintype.sum_bool]
  decide

section Vorgeschichte

variable {X H : Type}

/-- Der Leser kann die vollständige Vorgeschichte mitbenutzen.
Bei gleichem Bild und gleicher Vorgeschichte innerhalb der Paare
gilt die Auslassungsgrenze. Dazu muss auch jede zusätzliche Störgröße
entweder gleich oder ohne Einfluss auf den betrachteten Leser sein. -/
theorem paarweise (bild : Fall → X) (geschichte : Fall → H) (lesen : X → H → Option Bool)
    (w : Wechsel) (hb : gleich bild w) (hg : gleich geschichte w) :
    gesamt (fun p => lesen (bild p) (geschichte p)) ≤ 12 := by
  apply ausgeblendet (w := w)
  intro s j
  dsimp only
  rw [hb s j,hg s j]

/-- Ein fester Leser, der beide Seiten eines Paars richtig beantwortet,
muss sie unterscheiden können. Nur bei gleicher Vorgeschichte folgt
eine Unterscheidung im aktuellen Bild. -/
theorem bildunterschied (bild : Fall → X) (geschichte : Fall → H) (lesen : X → H → Option Bool)
    (w : Wechsel) (s j : Bool)
    (hg : geschichte (fall w s j false) = geschichte (fall w s j true))
    (h : passend (fun p => lesen (bild p) (geschichte p)) w s j = 1) :
    bild (fall w s j false) ≠ bild (fall w s j true) := by
  intro hb
  simp [passend,hb,hg] at h
  exact Bool.false_ne_true (Option.some.inj (h.1.symm.trans h.2))

/-- Gegenbeispiel. Bei einer festen Reihenfolge kann eine aus der
Vorgeschichte erkennbare eindeutige Position eine Tabelle adressieren.
Das Bild fehlt vollständig. Die Tabelle ist eine mathematische Kontrolle,
keine Erklärung gemessener Handlungen und kein Lernmodell. -/
theorem reihenfolge (position : Fall → Fin 16) (eindeutig : Function.Injective position) :
    ∃ lesen : Fin 16 → Option Bool, gesamt (fun p => lesen (position p)) = 16 := by
  classical
  refine ⟨fun i => some (ziel (Function.invFun position i)),(voll _).2.mpr ?_⟩
  intro p
  dsimp only
  rw [Function.leftInverse_invFun eindeutig p]

/-- In H277 steht bei Xmint zuerst Frage 49, bei Ymint zuerst Frage 50.
Das Bit bezeichnet die zweite Stellung innerhalb des Versuchspaars.
Es ist kein Eingabekanal der untersuchten Schaltung. -/
def zweite (p : Fall) := if p.2.2.1 then !p.2.1 else p.2.1

/-- Selbst die Antwort x in der ersten und y in der zweiten Stellung
erreicht zwölf Treffer, ohne eine Bildstelle auszuwerten. Das Stellungsbit
hängt bei festgelegter Frage nur vom Anfang des letzten Namens ab. -/
theorem nur_stellung (f : Bool → Option Bool) :
    gesamt (fun p => f (zweite p)) ≤ 12 ∧ gesamt (fun p => some (zweite p)) = 12 := by
  refine ⟨ausgeblendet (w := .ende) (fun _ _ => rfl),?_⟩
  simp only [gesamt,Fintype.sum_bool]
  decide

/-- Wäre diese Stellung erkennbar, ließe sich aus den Buchstaben und
der Stellung die Frage rekonstruieren. Auch mit der Frage, dem Ende
des ersten Namens und der Stellung allein wären alle Treffer möglich. -/
theorem stellung :
    (∃ f : Bool → Bool → Bool → Option Bool,
       gesamt (fun p => f (zweite p) p.2.2.1 p.2.2.2) = 16) ∧
    (∃ g : Bool → Bool → Bool → Option Bool,
       gesamt (fun p => g (zweite p) p.2.1 p.2.2.2) = 16) := by
  refine ⟨⟨fun k a b => some (if k == a then a else b),?_⟩,
          ⟨fun k q b => some (if q then b else k),?_⟩⟩ <;>
    rw [(voll _).2] <;> intro p <;> obtain ⟨s,q,a,b⟩ := p <;>
      cases q <;> cases a <;> rfl

end Vorgeschichte

/-- Volle Punktzahl erzwingt Invarianz unter Stammwechsel und unter
Änderung der gerade irrelevanten Buchstabenstelle. Ein perfekter
Treffer auf Konfliktpaaren allein belegt diese Invarianz noch nicht. -/
theorem irrelevant {f : Wahl} (h : gesamt f = 16) (s q a b : Bool) :
    f (s,q,a,b) = f (!s,q,a,b) ∧
    f (s,false,a,b) = f (s,false,a,!b) ∧
    f (s,true,a,b) = f (s,true,!a,b) := by
  simp [(voll f).2.mp h,ziel]

end Research.CrossedFolders
