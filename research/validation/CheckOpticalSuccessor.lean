import Mathlib

/-!
H230 und H231. Eine Quelle ist eine der 29 optischen Antworten
von H220. Ein Ziel ist eine solche Antwort oder die Abwesenheit
von Änderungsmerkmalen. Die Zähler lesen keine Taste und keine
Rückmeldung über den Erfolg einer Handlung. Die spätere Kopie
eines Motorereignisses begrenzt nur das Fortbestehen der Ruhe.

Die Aussagen beginnen bei der Änderungsoptik und den erkannten
Wirkungen. Sie betreffen die Vorhersagen vor der Motorintegration.
-/
namespace Research.OpticalSuccessor
open Finset

abbrev Quelle := Fin 29
abbrev Ziel := Option Quelle

structure Bild where
  erkannt : Finset Quelle
  aenderung : Bool

/-- Keine optische Antwort kann ohne Änderungsmerkmale entstehen.
Umgekehrt kann eine sichtbare Änderung unerkannt bleiben. -/
def moeglich (b : Bild) := b.aenderung = false → b.erkannt = ∅

def post (b : Bild) : Ziel → Bool
  | none => !b.aenderung
  | some i => decide (i ∈ b.erkannt)

theorem ohne_treffer (b : Bild) (h : b.erkannt = ∅) :
    (post b none = true ↔ b.aenderung = false) ∧ ∀ i, post b (some i) = false := by
  simp [post,h]

/-- Gleiche Vorgänger und Nachfolger sind als verschiedene
Zeitpunkte zulässig. Keine Verbindung vom letzten zum ersten Bild. -/
def paare (xs : List Bild) := xs.zip xs.tail

theorem naechstes (a b : Bild) (xs : List Bild) :
    paare (a :: b :: xs) = (a,b) :: paare (b :: xs) := rfl

theorem anzahl (xs : List Bild) : (paare xs).length = xs.length - 1 := by
  simp [paare]

/-- Die gleichzeitige Kontrolle lässt wie der direkte Vergleich
die erste Zielbeobachtung aus. -/
theorem kurs (xs : List Bild) (h : xs.length = 48) :
    (paare xs).length = 47 ∧
    (xs.tail.map fun b => (b,b)).length = 47 ∧
    (xs.zip (xs.drop 2)).length = 46 := by simp [anzahl,h]

def zusammen (i : Quelle) (z : Ziel) (p : Bild × Bild) :=
  decide (i ∈ p.1.erkannt) && post p.2 z

def lernen (i : Quelle) (z : Ziel) (n : ℕ) (ps : List (Bild × Bild)) :=
  ps.foldl (fun w p => if zusammen i z p then min 2 (w+1) else w) n

def gewicht (xs : List Bild) (i : Quelle) (z : Ziel) := lernen i z 0 (paare xs)

theorem saettigung (i : Quelle) (z : Ziel) (ps : List (Bild × Bild))
    (n : ℕ) (hn : n ≤ 2) :
    lernen i z n ps = min 2 (n + ps.countP (zusammen i z)) := by
  induction ps generalizing n with
  | nil => simp [lernen,min_eq_right hn]
  | cons p ps ih =>
    change lernen i z (if zusammen i z p then min 2 (n+1) else n) ps = _
    rw [ih _ (by split <;> omega),List.countP_cons]
    split <;> omega

theorem aktiv (xs : List Bild) (i : Quelle) (z : Ziel) :
    gewicht xs i z = 2 ↔ 2 ≤ (paare xs).countP (zusammen i z) := by
  rw [gewicht,saettigung _ _ _ _ (by decide)]
  omega

/-- Alle späteren Beobachtungen lassen einen einmal gesättigten
Kontakt bestehen, auch wenn sie eine andere Fortsetzung zeigen. -/
theorem fest (i : Quelle) (z : Ziel) (ps : List (Bild × Bild)) :
    lernen i z 2 ps = 2 := by rw [saettigung _ _ _ _ le_rfl]; omega

theorem fortsetzung (xs ys : List Bild) (i : Quelle) (z : Ziel)
    (h : gewicht xs i z = 2) : gewicht (xs ++ ys) i z = 2 := by
  have anfang : ∃ ps, paare (xs ++ ys) = paare xs ++ ps := by
    clear h
    induction xs with
    | nil => exact ⟨paare ys,rfl⟩
    | cons a xs ih =>
      cases xs with
      | nil => exact ⟨paare (a :: ys),rfl⟩
      | cons b xs =>
        obtain ⟨ps,hp⟩ := ih
        rw [List.cons_append] at hp
        exact ⟨ps,by rw [List.cons_append,List.cons_append,naechstes,naechstes,
                           List.cons_append,hp]⟩
  obtain ⟨ps,hp⟩ := anfang
  rw [gewicht,hp,lernen,List.foldl_append]
  change lernen i z (gewicht xs i z) ps = 2
  rw [h,fest]

/-- In einer gleichzeitigen Kontrolle ist eine Verbindung zur
Ruhe ausgeschlossen. Jedes Bild mit einer erkannten Quelle hat
dort bereits mindestens ein Änderungsmerkmal. -/
theorem gleichzeitig (xs : List Bild) (i : Quelle) (h : ∀ b ∈ xs, moeglich b) :
    lernen i none 0 (xs.map fun b => (b,b)) = 0 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have nein : zusammen i none (b,b) = false := by
      cases hb : b.aenderung with
      | true => simp [zusammen,post,hb]
      | false => simp [zusammen,h b (by simp) hb]
    rw [List.map_cons,lernen,List.foldl_cons,nein]
    exact ih fun c hc => h c (List.mem_cons_of_mem _ hc)

/-- Jede Quelle wirkt über ihren eigenen Kontakt. Einzelne
Treffer verschiedener Quellen summieren sich nicht zur Schwelle. -/
def folge (xs : List Bild) (X : Finset Quelle) (z : Ziel) : Prop :=
  ∃ i ∈ X, gewicht xs i z = 2

theorem abruf (xs : List Bild) (X : Finset Quelle) (z : Ziel) :
    folge xs X z ↔ ∃ i ∈ X, 2 ≤ (paare xs).countP (zusammen i z) := by
  simp only [folge,aktiv]

theorem ohne_quelle (xs : List Bild) (z : Ziel) : ¬ folge xs ∅ z := by simp [folge]

theorem mehrere (xs : List Bild) (X Y : Finset Quelle) (z : Ziel) :
    folge xs (X ∪ Y) z ↔ folge xs X z ∨ folge xs Y z := by
  simp only [folge,mem_union]
  grind

def eindeutig (f : Ziel → Prop) (z : Ziel) := f z ∧ ∀ y, f y → y = z

/-- Für eine eindeutige Fortsetzung muss jede aktive Quelle bei
allen anderen Zielen unter der Schwelle bleiben. -/
theorem genau (xs : List Bild) (X : Finset Quelle) (z : Ziel) :
    eindeutig (folge xs X) z ↔
      (∃ i ∈ X, 2 ≤ (paare xs).countP (zusammen i z)) ∧
      ∀ i ∈ X, ∀ y, y ≠ z → (paare xs).countP (zusammen i y) < 2 := by
  simp only [eindeutig,abruf]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi y hy
    exact lt_of_not_ge fun hn => hy (h y ⟨i,hi,hn⟩)
  · rintro h y ⟨i,hi,hn⟩
    by_contra hy
    exact (h i hi y hy).not_ge hn

/-- Eine zusätzliche Quelle kann fremde Antworten aktivieren.
Die normale Bildvorhersage bleibt vollständig erhalten. -/
def kombiniert (bild : Ziel → Prop) (xs : List Bild) (X : Finset Quelle) (z : Ziel) :=
  bild z ∨ folge xs X z

theorem ergaenzung (bild : Ziel → Prop) (xs : List Bild) (X : Finset Quelle) (z : Ziel)
    (h : eindeutig (folge xs X) z) :
    eindeutig (kombiniert bild xs X) z ↔ ∀ y, bild y → y = z := by
  unfold eindeutig kombiniert at *
  grind

/-- Zwei Kontexte verlangen unterschiedliche Fortsetzungen. Bei
derselben erkannten Quelle kann der Zeitkontakt allein höchstens
eine der beiden eindeutig vorhersagen. -/
theorem kontext (xs : List Bild) (X : Finset Quelle) (z y : Ziel) (h : z ≠ y) :
    ¬ (eindeutig (folge xs X) z ∧ eindeutig (folge xs X) y) := by
  rintro ⟨hz,hy⟩
  exact h (hy.2 z hz.1)

section Ruhe

structure Beobachtung where
  bild : Bild
  kopie : Bool

def ungestoert (e : Beobachtung) :=
  e.bild.aenderung = false ∧ e.kopie = false

/-- Nur die zeitliche Ruhe kann fortbestehen. Das Halten wird von
einer frischen Vorhersage unterschieden. Eine neue optische Antwort
kann zeitgleich mit einer Kopie selbst wieder Ruhe vorhersagen. -/
def ruhe (xs : List Bild) (vorher : Prop) (e : Beobachtung) : Prop :=
  folge xs e.bild.erkannt none ∨ (vorher ∧ ungestoert e)

theorem ohne_aenderung (xs : List Bild) (vorher : Prop) (e : Beobachtung)
    (h : moeglich e.bild) (ha : e.bild.aenderung = false) :
    (ruhe xs vorher e ↔ vorher ∧ e.kopie = false) ∧
      ∀ i, ¬ folge xs e.bild.erkannt (some i) := by
  simp [ruhe,ungestoert,h ha,ohne_quelle,ha]

/-- Eine unerkannte Änderung beendet die zeitliche Ruhe auch bei
fehlender Kopie. Sie löst keine weitere optische Vorhersage aus. -/
theorem unterbrechung (xs : List Bild) (vorher : Prop) (e : Beobachtung)
    (h : e.bild.erkannt = ∅) (ha : e.bild.aenderung = true ∨ e.kopie = true) :
    ¬ ruhe xs vorher e ∧ ∀ i, ¬ folge xs e.bild.erkannt (some i) := by
  rcases ha with ha | ha <;> simp [ruhe,ungestoert,h,ohne_quelle,ha]

/-- Über beliebig viele Fenster ohne erkannte Quelle bleibt die
Ruhe genau dann erhalten, wenn sie anfangs anlag und keine Kopie
und kein Änderungsmerkmal die Folge unterbrochen haben. -/
theorem dauer (xs : List Bild) (vorher : Prop) (es : List Beobachtung)
    (h : ∀ e ∈ es, e.bild.erkannt = ∅) :
    (es.foldl (ruhe xs) vorher) ↔ vorher ∧ ∀ e ∈ es, ungestoert e := by
  induction es generalizing vorher with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons,ih _ (fun x hx => h _ (List.mem_cons_of_mem _ hx))]
    simp [ruhe,h e (by simp),ohne_quelle,and_assoc]

end Ruhe

section Grenzen

def reiz (i : Quelle) : Bild := ⟨{i},true⟩
def leer : Bild := ⟨∅,false⟩
def unerkannt : Bild := ⟨∅,true⟩

/-- Am Kursbeginn ist die Liste der erkannten Antworten leer.
Alle folgenden Beispiele können als Teilfolge nach diesem Bild
gelesen werden. Dieses erste Bild ist selbst kein Ziel. -/
theorem anfang (a : Bild) (xs : List Bild) (i : Quelle) (z : Ziel)
    (h : a.erkannt = ∅) : gewicht (a :: xs) i z = gewicht xs i z := by
  cases xs with
  | nil => rfl
  | cons b ys =>
    have nein : zusammen i z (a,b) = false := by simp [zusammen,h]
    rw [gewicht,naechstes,lernen,List.foldl_cons,nein]
    rfl

/-- Bei zweimaliger Beobachtung desselben Übergangs in dieser
Folge ist nur die Vorwärtsrichtung bestätigt. Eine Kopplung des
letzten mit dem ersten Bild würde die Rückrichtung verfälschen. -/
theorem richtung :
    let xs := [reiz 0,reiz 1,reiz 0,reiz 1]
    gewicht xs 0 (some 1) = 2 ∧ gewicht xs 1 (some 0) = 1 ∧
    gewicht xs 0 none = 0 := by
  decide +kernel

/-- Bei einer alternierenden Bildfolge verfestigt ein Versatz um
zwei stattdessen den Übergang zur gleichen Antwort. -/
theorem doppelter_versatz :
    let xs := [reiz 0,reiz 1,reiz 0,reiz 1,reiz 0,reiz 1]
    let ps := xs.zip (xs.drop 2)
    gewicht xs 0 (some 0) = 0 ∧ gewicht xs 0 (some 1) = 2 ∧
      lernen 0 (some 0) 0 ps = 2 ∧ lernen 0 (some 1) 0 ps = 0 := by
  decide +kernel

/-- Trotz gleicher leerer Antwortmengen der jeweils zweiten
Beobachtung lernen nur leere Änderungen ein Ruhesignal. -/
theorem leere_optik :
    gewicht [reiz 0,leer,reiz 0,leer] 0 none = 2 ∧
    gewicht [reiz 0,unerkannt,reiz 0,unerkannt] 0 none = 0 := by
  decide +kernel

/-- Eine Quelle wurde sowohl vor einer Wirkung als auch vor
sensorischer Ruhe zweimal beobachtet. Beide Kontakte können
gleichzeitig wirksam sein. -/
theorem konkurrenz :
    let xs := [reiz 0,reiz 1,reiz 0,reiz 1,reiz 0,leer,reiz 0,leer]
    folge xs {0} (some 1) ∧ folge xs {0} none := by
  simp only [folge,mem_singleton,exists_eq_left]
  decide +kernel

/-- Auch bei einem für den neuen Auftrag falschen Anfang 0
wird die gelernte Fortsetzung 1 vorgeschlagen. Sie kann sogar
zum nächsten sichtbaren Bild passen, obwohl beispielsweise 2
verlangt ist. Bei Ruhe im nächsten Bild ist sie auch als
Vorhersage der beobachteten Wirkung falsch. -/
theorem fehlstart :
    let xs := [reiz 0,reiz 1,reiz 0,reiz 1]
    let erstes := reiz 0
    folge xs erstes.erkannt (some 1) ∧ post (reiz 1) (some 1) = true ∧
      ¬ folge xs erstes.erkannt (some 2) ∧ post leer (some 1) = false ∧
      ¬ folge xs erstes.erkannt none := by
  simp only [folge,reiz,mem_singleton,exists_eq_left]
  decide +kernel

end Grenzen
end Research.OpticalSuccessor
