import Std

/-!
H170. Die Prognose umfasst nur die erste freie Wahl. Die folgenden drei
Wahlen und die am Ende gemessene Übereinstimmung mit dem Vorlagenbild
bleiben offen. Die Aussagen betreffen mögliche Wertungen, keine Garantie,
dass ein bestimmtes Netz oder der Gast eine solche Fortsetzung erzeugt.
-/
namespace Research.RepeatDecision

variable {K : Type}

structure Rest (K : Type) where
  zweite : Option K
  dritte : Option K
  vierte : Option K

def tasten (a : Option K) (r : Rest K) :=
  [a, r.zweite, r.dritte, r.vierte].filterMap id

def kopie (k : K) (a : Option K) (r : Rest K) (bild : Bool) :=
  tasten a r = [k] ∧ bild = true

def still (a : Option K) (r : Rest K) := tasten a r = []

def ruhe : Rest K := ⟨none, none, none⟩

/-- Ein einziger späterer Anschlag verletzt die Aufforderung zur Stille. -/
theorem stille (a : Option K) (r : Rest K) :
    still a r ↔ a = none ∧ r = ruhe := by
  rcases r with ⟨b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [still, tasten, ruhe]

/-- Wird wie bei Aufgabe 34 eine Taste vorhergesagt, muss sie passen.
Alle weiteren Fenster müssen frei von Anschlägen sein und das Endbild stimmen. -/
theorem sofort (k x : K) (r : Rest K) (bild : Bool) :
    kopie k (some x) r bild ↔ x = k ∧ r = ruhe ∧ bild = true := by
  have h := stille (K := K) none r
  simp only [still, true_and] at h
  simp only [kopie, tasten, List.filterMap_cons, id_eq, List.cons.injEq, and_assoc] at *
  rw [h]

/-- Eine Pause wie bei Aufgabe 36 lässt drei mögliche Zeitpunkte offen. -/
theorem spaeter (k : K) (r : Rest K) (bild : Bool) :
    kopie k none r bild ↔
      (r = ⟨some k, none, none⟩ ∨ r = ⟨none, some k, none⟩ ∨ r = ⟨none, none, some k⟩) ∧
      bild = true := by
  rcases r with ⟨b,c,d⟩
  cases b <;> cases c <;> cases d <;> simp [kopie, tasten]

/-- Exakte Bedingung für die Lösbarkeit eines Gegenpaars anhand beider
Erstwahlen. Eine anfängliche Pause bei beiden Aufträgen ist vereinbar
mit einer späteren Unterscheidung. Eine falsche Taste bleibt ein Fehler. -/
theorem moeglich (k : K) (a b : Option K) :
    (∃ r s bild, kopie k a r bild ∧ still b s) ↔
      (a = none ∨ a = some k) ∧ b = none := by
  constructor
  · rintro ⟨r,s,bild,h,g⟩
    refine ⟨?_, ((stille b s).mp g).1⟩
    cases a with
    | none => exact Or.inl rfl
    | some x => exact Or.inr (congrArg some ((sofort k x r bild).mp h).1)
  · rintro ⟨h,rfl⟩
    rcases h with rfl | rfl
    · exact ⟨⟨some k, none, none⟩, ruhe, true, ⟨rfl,rfl⟩, rfl⟩
    · exact ⟨ruhe, ruhe, true, ⟨rfl,rfl⟩, rfl⟩

/-- Auch bei den erwarteten ersten Wahlen können beide Tests scheitern.
Im ersten fehlt allein die sichtbare Wirkung, im zweiten folgt eine Taste. -/
theorem grenzen (k : K) :
    tasten (some k) ruhe = [k] ∧ ¬ kopie k (some k) ruhe false ∧
      ¬ still none ⟨none, none, some k⟩ := by
  simp [kopie, tasten, stille, ruhe]

end Research.RepeatDecision
