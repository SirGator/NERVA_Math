import Std

/-!
H160. In einer Zeile stehen der Motoranfang und alle Ankünfte fest.
Eine Spalte liefert die archivierten lokalen Ströme von 29 Zellen.
Jedes Fenster E enthält auch seine Position und die extern festgelegten
Impulse. Die Motordynamik kennt von den Strömen allein die Faktoren.
Der Zustand S beinhaltet die Uhren, eventuellen Zufallszustand und alle
für die letzte Wahl benötigten Messwerte. Vorherige Vorschläge ändern
weder die vorgegebenen Eingänge noch die Umgebung.
-/
namespace Research.ContextCross

abbrev Port := Fin 29
abbrev Arm := Fin 3
abbrev Strom (E : Type) := E → Port → Int

variable {S E K : Type}

def faktor (x : Int) : Nat := if x < 0 then 56 else 63

def lauf (takt : S → E → (Port → Nat) → S) (d : Strom E) (s : S) : List E → S
  | [] => s
  | e :: es => lauf takt d (takt s e (fun p => faktor (d e p))) es

/-- Null und positive Werte zählen gemeinsam. Übereinstimmung ist nur
auf den wirklich verwendeten Fenstern der jeweiligen Zeile nötig. -/
theorem gleich (takt : S → E → (Port → Nat) → S) (d f : Strom E) (s : S)
    (es : List E) (h : ∀ e ∈ es, ∀ p, d e p < 0 ↔ f e p < 0) :
    lauf takt d s es = lauf takt f s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have jetzt : (fun p => faktor (d e p)) = (fun p => faktor (f e p)) := by
      funext p
      simp only [faktor, h e (by simp) p]
    rw [lauf, lauf, jetzt]
    exact ih _ fun z hz => h z (List.mem_cons_of_mem _ hz)

/-- Ein Wahlwechsel bei festem Motoranfang setzt mindestens eine
geänderte Zuordnung zur schnellen oder langsamen Abklingrate voraus.
Die erste freie Wahl darf auch Stille sein. -/
theorem wechsel (takt : S → E → (Port → Nat) → S) (wahl : S → Option K)
    (d f : Strom E) (s : S) (es : List E)
    (h : wahl (lauf takt d s es) ≠ wahl (lauf takt f s es)) :
    ∃ e ∈ es, ∃ p, faktor (d e p) ≠ faktor (f e p) := by
  apply Classical.byContradiction
  intro nein
  apply h
  apply congrArg wahl
  apply gleich
  intro e he p
  have eq : faktor (d e p) = faktor (f e p) :=
    Classical.byContradiction fun diff => nein ⟨e, he, p, diff⟩
  unfold faktor at eq
  by_cases hd : d e p < 0 <;> by_cases hf : f e p < 0 <;> simp [hd, hf] at eq ⊢

/-- Wird nur Fenster u ersetzt, muss ein für die Wahl notwendiger
Faktorwechsel genau dort liegen. Dies belegt keine hinreichende
Wirkung einer einzelnen der 29 Zellen. -/
theorem ein_fenster (takt : S → E → (Port → Nat) → S) (wahl : S → Option K)
    (d f : Strom E) (s : S) (es : List E) (u : E)
    (fest : ∀ e ∈ es, e ≠ u → d e = f e)
    (h : wahl (lauf takt d s es) ≠ wahl (lauf takt f s es)) :
    u ∈ es ∧ ∃ p, faktor (d u p) ≠ faktor (f u p) := by
  obtain ⟨e, he, p, hp⟩ := wechsel takt wahl d f s es h
  have eq : e = u := Classical.byContradiction fun ne =>
    hp (congrArg faktor (congrFun (fest e he ne) p))
  subst e
  exact ⟨he, p, hp⟩

/-- Ein vereinfachter Schwellwertleser trennt nicht jede Restladung.
Auch zwei verschiedene Endzustände können dieselbe aktive Wahl ergeben. -/
theorem keine_umkehrung :
    let takt := fun (s : Nat) (a : Nat) (k : Port → Nat) => k 0 * s / 64 + a
    let wahl := fun s : Nat => if 50 ≤ s then some (0 : Port) else none
    let a := lauf takt (fun _ _ => -1) 64 [0]
    let b := lauf takt (fun _ _ => 0) 64 [0]
    a = 56 ∧ b = 63 ∧ a ≠ b ∧ wahl a = some 0 ∧ wahl b = wahl a := by
  decide +kernel

/-- Jede getestete Zeile reagiert auf denselben Spaltentausch.
Ein reines Zeilenmodell ist damit selbst auf diesen neun Fällen
ausgeschlossen. Andere Motoranfänge oder Aufgaben sind nicht erfasst. -/
theorem kreuzung (M : Arm → Arm → Option K) (b c : Arm)
    (konstant : ∀ i j, M i j = M 0 j) (verschieden : M 0 b ≠ M 0 c) :
    (∀ i, M i b ≠ M i c) ∧ ¬ ∃ g : Arm → Option K, ∀ i j, M i j = g i := by
  constructor
  · intro i
    rw [konstant i b, konstant i c]
    exact verschieden
  · rintro ⟨g, h⟩
    exact verschieden ((h 0 b).trans (h 0 c).symm)

end Research.ContextCross
