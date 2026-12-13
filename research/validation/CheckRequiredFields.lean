import Mathlib

/-!
H241. Ein Lehrpaar enthält die aktiven Codes eines Bildes und
die optischen Antworten des Folgebildes. Die Aussagen gelten für
jede einzelne Antwort, auch für den gesonderten Ruheausgang.
Aufgabe, Tastenname und Nutzen sind keine Eingänge der Lernregel.
-/
namespace Research.RequiredFields
open Finset

abbrev Lehrpaar (I K : Type) := Finset I × Finset K

structure Spur (I : Type) where
  zahl : ℕ
  pflicht : Finset I

variable {I K : Type} [DecidableEq I] [DecidableEq K]

/-- Die erste Beobachtung der Bahn legt ihre Menge an. Jeder weitere
Treffer bildet den Schnitt, auch bei bereits gesättigtem Zähler. -/
def schritt (y : K) (s : Spur I) (e : Lehrpaar I K) : Spur I :=
  if y ∈ e.2 then
    ⟨min 2 (s.zahl + 1), if s.zahl = 0 then e.1 else s.pflicht ∩ e.1⟩
  else s

variable (D : List (Lehrpaar I K)) (y : K)

def stand := D.foldl (schritt y) (⟨0, ∅⟩ : Spur I)
def treffer := D.countP fun e => decide (y ∈ e.2)

theorem nachtrag (e : Lehrpaar I K) :
    stand (D ++ [e]) y = schritt y (stand D y) e := by
  simp [stand]

theorem zaehler : (stand D y).zahl = min 2 (treffer D y) := by
  induction D using List.reverseRecOn with
  | nil => simp [stand, treffer]
  | append_singleton D e ih =>
    rw [nachtrag]
    unfold treffer at ih ⊢
    by_cases h : y ∈ e.2 <;> simp [schritt, h, ih]
    omega

theorem leer : (stand D y).zahl = 0 ↔ ∀ e ∈ D, y ∉ e.2 := by
  rw [zaehler]
  simp [treffer]

/-- Die schrittweise gespeicherte Menge besteht nach dem ersten
Treffer genau aus den Codes aller Vorbilder dieser Bahn. -/
theorem schnitt (i : I) (h : (stand D y).zahl ≠ 0) :
    i ∈ (stand D y).pflicht ↔ ∀ e ∈ D, y ∈ e.2 → i ∈ e.1 := by
  induction D using List.reverseRecOn with
  | nil => simp [stand] at h
  | append_singleton D e ih =>
    rw [nachtrag] at h ⊢
    rw [List.forall_mem_append, List.forall_mem_singleton]
    by_cases hy : y ∈ e.2
    · by_cases hz : (stand D y).zahl = 0
      · have ha : ∀ a ∈ D, y ∈ a.2 → i ∈ a.1 :=
          fun a aD ay => False.elim ((leer D y).mp hz a aD ay)
        rw [and_iff_right ha]
        simp [schritt, hy, hz]
      · simp [schritt, hy, hz, ih hz]
    · simp [schritt, hy] at h
      simp [schritt, hy, ih h]

theorem nach_saettigung (e : Lehrpaar I K) (h : (stand D y).zahl = 2) (he : y ∈ e.2) :
    (stand (D ++ [e]) y).zahl = 2 ∧
    (stand (D ++ [e]) y).pflicht = (stand D y).pflicht ∩ e.1 := by
  simp [nachtrag, schritt, he, h]

def vertraut (X : Finset I) :=
  X.filter fun i => 2 ≤ D.countP fun e => decide (i ∈ e.1)

def bestaetigt (i : I) :=
  2 ≤ D.countP fun e => decide (i ∈ e.1 ∧ y ∈ e.2)

def alt (X : Finset I) :=
  (vertraut D X).Nonempty ∧ ∀ i ∈ vertraut D X, bestaetigt D y i

def neu (X : Finset I) :=
  alt D y X ∧ (stand D y).zahl = 2 ∧ (stand D y).pflicht ⊆ X

/-- Jeder nach mindestens zwei Treffern noch notwendige Code hat
auch den lokalen Koinzidenzzähler der Bahn gesättigt. -/
theorem pflicht_bestaetigt (i : I) (h : (stand D y).zahl = 2)
    (hi : i ∈ (stand D y).pflicht) : bestaetigt D y i := by
  have gemeinsam := (schnitt D y i (by omega)).mp hi
  have anzahl : 2 ≤ treffer D y := by rw [zaehler] at h; omega
  apply anzahl.trans
  apply List.countP_mono_left
  intro e he hy
  exact decide_eq_true ⟨gemeinsam e he (of_decide_eq_true hy), of_decide_eq_true hy⟩

/-- Eine alte positive Vorhersage belegt bereits zwei Beobachtungen
der Bahn. Die neue Einschränkung liegt daher im zweiten Mengenvergleich. -/
theorem bereit (X : Finset I) (h : alt D y X) : (stand D y).zahl = 2 := by
  obtain ⟨i, hi⟩ := h.1
  rw [zaehler]
  apply min_eq_left
  apply (h.2 i hi).trans
  apply List.countP_mono_left
  intro e _ he
  exact decide_eq_true (of_decide_eq_true he).2

theorem zusatz (X : Finset I) (h : alt D y X) :
    neu D y X ↔ (stand D y).pflicht ⊆ X := by
  simp [neu, h, bereit D y X h]

/-- Es genügt, dass die vertrauten Codes eine nichtleere Teilmenge
bilden. Die alte Regel kann nach Verlust der Frage weiter feuern. -/
theorem teilmenge (X Z : Finset I) (h : alt D y X)
    (hz : (vertraut D Z).Nonempty) (sub : vertraut D Z ⊆ vertraut D X) :
    alt D y Z :=
  ⟨hz, fun i hi => h.2 i (sub hi)⟩

theorem zurueckweisung (X Z : Finset I) (h : alt D y X)
    (hz : (vertraut D Z).Nonempty) (sub : vertraut D Z ⊆ vertraut D X)
    (i : I) (hi : i ∈ (stand D y).pflicht) (fehlt : i ∉ Z) :
    alt D y Z ∧ ¬ neu D y Z :=
  ⟨teilmenge D y X Z h hz sub, fun hn => fehlt (hn.2.2 hi)⟩

/-- Bei mindestens zwei Vorführungen desselben nichtleeren Bildes
für die Bahn bleibt das Bild akzeptiert. Beliebige weitere Lehrpaare
sind zulässig, auch solche mit einer anderen Antwort. -/
theorem wiederholung (X : Finset I) (hx : X.Nonempty)
    (h : 2 ≤ D.countP fun e => decide (e.1 = X ∧ y ∈ e.2)) :
    neu D y X := by
  have hb (i : I) (hi : i ∈ X) : bestaetigt D y i := by
    apply h.trans
    apply List.countP_mono_left
    intro e _ he
    obtain ⟨eq, hy⟩ := of_decide_eq_true he
    exact decide_eq_true ⟨eq.symm ▸ hi, hy⟩
  have ha : alt D y X := by
    refine ⟨?_, fun i hi => hb i (mem_filter.mp hi).1⟩
    obtain ⟨i, hi⟩ := hx
    refine ⟨i, mem_filter.mpr ⟨hi, ?_⟩⟩
    apply (hb i hi).trans
    apply List.countP_mono_left
    intro e _ he
    exact decide_eq_true (of_decide_eq_true he).1
  apply (zusatz D y X ha).mpr
  obtain ⟨e, he, hy⟩ := List.countP_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) h)
  obtain ⟨eq, hit⟩ := of_decide_eq_true hy
  intro i hi
  rw [← eq]
  exact (schnitt D y i (by rw [bereit D y X ha]; decide)).mp hi e he hit

section Grenzen

/-- Code 0 ist die Quelle, Code 1 kann ein zufällig immer sichtbarer
Begleiter sein. Ohne ihn bleibt die alte Antwort positiv. Erst ein
weiteres Vorbild ohne den Begleiter löst diese Bindung wieder. -/
def gemeinsam : List (Lehrpaar ℕ Bool) :=
  [({0, 1}, {true}), ({0, 1}, {true})]

theorem begleiter :
    neu gemeinsam true {0, 1} ∧ alt gemeinsam true {0} ∧ ¬ neu gemeinsam true {0} ∧
    neu (gemeinsam ++ [({0}, {true})]) true {0} := by
  unfold neu alt bestaetigt
  decide +kernel

/-- Das neue Kontextmerkmal 2 war erst einmal zu sehen. Für das
Bild mit der anderen beobachteten Antwort feuert die alte Bahn
weiterhin. Auch alle notwendigen Merkmale sind gleichzeitig aktiv. -/
theorem falscher_kontext :
    let D := gemeinsam ++ [({0, 1, 2}, {false})]
    neu D true {0, 1, 2} ∧ ¬ neu D false {0, 1, 2} := by
  dsimp only
  unfold neu alt bestaetigt
  decide +kernel

/-- Auch bei getrennten Vorführungen können dieselben notwendigen
Codes für eine optische Wirkung und für Ruhe übrig bleiben. -/
def zweiBahnen : List (Lehrpaar ℕ (Option Bool)) :=
  [({0, 1}, {some true}), ({0, 2}, {some true}), ({0, 3}, {none}), ({0, 4}, {none})]

theorem konflikt :
    neu zweiBahnen (some true) {0} ∧ neu zweiBahnen none {0} := by
  unfold neu alt bestaetigt
  decide +kernel

end Grenzen
end Research.RequiredFields
