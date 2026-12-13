import Mathlib

/-!
H208. In einem freien Fenster wird ausschließlich der lokale Abzug
für die eigene Kopie entfernt. Die Prüfung trennt lokalen Impuls,
Motorimpulse und eindeutige Tastenwahl. Die Beschränkung auf eine
veränderte Motorbahn ist eine gesondert zu prüfende Voraussetzung.
Die Rechnung trifft keine Aussage über Absicht oder Folgefenster.
-/
namespace Research.CopyPause

/-- D enthält den gegebenenfalls bereits abgezogenen Betrag. -/
def ohne (kopie : Bool) (D : ℤ) := D + if kopie then 128 else 0

theorem lokal (kopie : Bool) (D : ℤ) :
    (D < 8 ∧ 8 ≤ ohne kopie D) ↔ kopie = true ∧ -120 ≤ D ∧ D ≤ 7 := by
  cases kopie <;> simp [ohne]
  omega

theorem erhalten (kopie : Bool) (D : ℤ) (h : 8 ≤ D) : 8 ≤ ohne kopie D := by
  cases kopie <;> simp [ohne] <;> omega

section Motor

variable {J R : Type} [LinearOrder R] [Zero R]
variable {r s : J → R} {a p : J}

/-- Ein Rang von null steht für eine stumme Motorzelle. Aktive
Ränge werden wie im Dekodierer anhand des vollständigen Tupels
verglichen. Gleiche Impulszahlen allein sind kein Gleichstand. -/
def sieg (r : J → R) (p : J) :=
  0 < r p ∧ ∀ j, j ≠ p → r j < r p

def pause (r : J → R) := ¬ ∃ p, sieg r p
def stille (r : J → R) := ∀ j, r j = 0

def gleichstand (r : J → R) :=
  ∃ i j, i ≠ j ∧ 0 < r i ∧ r i = r j ∧ ∀ k, r k ≤ r i

theorem einteilung [Fintype J] (h : ∀ j, 0 ≤ r j) :
    pause r ↔ stille r ∨ gleichstand r := by
  constructor
  · intro hp
    by_cases still : stille r
    · exact Or.inl still
    right
    unfold stille at still
    push Not at still
    obtain ⟨j, hj⟩ := still
    obtain ⟨i, _, hm⟩ := Finset.exists_max_image Finset.univ r ⟨j, Finset.mem_univ _⟩
    have oben (k : J) := hm k (Finset.mem_univ k)
    have pos := (lt_of_le_of_ne (h j) (Ne.symm hj)).trans_le (oben j)
    by_contra hn
    apply hp
    refine ⟨i, pos, fun k hk => lt_of_le_of_ne (oben k) fun he => ?_⟩
    exact hn ⟨i, k, hk.symm, pos, he.symm, oben⟩
  · rintro (still | ⟨i, j, ij, _, he, oben⟩) ⟨p, pos, vor⟩
    · exact pos.ne (still p).symm
    · by_cases hi : i = p
      · subst p
        exact (vor j ij.symm).ne he.symm
      · exact (vor i hi).not_ge (oben p)

/-- Alle anderen Bahnen behalten ihren ganzen Rang. -/
def nur (r s : J → R) (a : J) := ∀ j, j ≠ a → s j = r j

theorem aus_stille (fest : nur r s a) (still : stille r) :
    sieg s p ↔ p = a ∧ 0 < s a := by
  constructor
  · rintro ⟨pos, _⟩
    have he : p = a := by
      by_contra hp
      rw [fest p hp, still] at pos
      exact lt_irrefl _ pos
    exact ⟨he, he ▸ pos⟩
  · rintro ⟨rfl, pos⟩
    exact ⟨pos, fun j hj => by rw [fest j hj, still]; exact pos⟩

/-- Im Ausnahmefall teilen sich genau a und p den positiven
Spitzenrang. Alle weiteren Ränge sind strikt kleiner. -/
def zweier (r : J → R) (a p : J) :=
  p ≠ a ∧ 0 < r p ∧ r a = r p ∧ ∀ j, j ≠ a → j ≠ p → r j < r p

theorem ausnahme (fest : nur r s a) (alt : pause r) (anders : p ≠ a) :
    sieg s p ↔ zweier r a p ∧ s a < r a := by
  rw [sieg, fest p anders]
  constructor
  · rintro ⟨pos, vor⟩
    have rest (j : J) (ja : j ≠ a) (jp : j ≠ p) : r j < r p := by
      rw [← fest j ja]
      exact vor j jp
    have gleich : r a = r p := by
      rcases lt_trichotomy (r a) (r p) with h | h | h
      · apply False.elim
        apply alt
        refine ⟨p, pos, fun j jp => ?_⟩
        by_cases ja : j = a
        · rwa [ja]
        · exact rest j ja jp
      · exact h
      · apply False.elim
        apply alt
        refine ⟨a, pos.trans h, fun j ja => ?_⟩
        by_cases jp : j = p
        · rwa [jp]
        · exact (rest j ja jp).trans h
    exact ⟨⟨anders, pos, gleich, rest⟩, gleich.symm ▸ vor a anders.symm⟩
  · rintro ⟨⟨_, pos, he, rest⟩, kleiner⟩
    refine ⟨pos, fun j jp => ?_⟩
    by_cases ja : j = a
    · rwa [ja, ← he]
    · rw [fest j ja]
      exact rest j ja jp

/-- Bei einem Wechsel von Pause zu einer Taste gewinnt die
geänderte Bahn genau dann, wenn ihr Rang gestiegen ist. -/
theorem richtung (fest : nur r s a) (alt : pause r) (neu : sieg s p) :
    p = a ↔ r a < s a := by
  constructor
  · rintro rfl
    by_contra! h
    apply alt
    refine ⟨p, neu.1.trans_le h, fun j hj => ?_⟩
    rw [← fest j hj]
    exact (neu.2 j hj).trans_le h
  · intro hoeher
    by_contra hp
    exact hoeher.asymm ((ausnahme fest alt hp).mp neu).2

theorem nicht_sinkend (fest : nur r s a) (alt : pause r) (neu : sieg s p)
    (h : r a ≤ s a) : p = a := by
  by_contra hp
  exact h.not_gt ((ausnahme fest alt hp).mp neu).2

/-- Bei ansonsten identischer Rechnung kann sich ohne neuen
lokalen Impuls kein Motorwert ändern. Diese Annahme liefert zusammen
mit der gemessenen Rangbeschränkung das notwendige Kopieintervall
und die beiden möglichen Arten eines Übergangs aus der Pause. -/
theorem uebergang (kopie : Bool) (D : ℤ)
    (gleich : ¬ (D < 8 ∧ 8 ≤ ohne kopie D) → s = r)
    (fest : nur r s a) (alt : pause r) (neu : sieg s p) :
    kopie = true ∧ -120 ≤ D ∧ D ≤ 7 ∧
      ((p = a ∧ r a < s a) ∨ (zweier r a p ∧ s a < r a)) := by
  have impuls : D < 8 ∧ 8 ≤ ohne kopie D := by
    by_contra hn
    exact alt ⟨p, gleich hn ▸ neu⟩
  obtain ⟨hk, hu, ho⟩ := (lokal kopie D).mp impuls
  refine ⟨hk, hu, ho, ?_⟩
  by_cases ha : p = a
  · exact Or.inl ⟨ha, (richtung fest alt neu).mp ha⟩
  · exact Or.inr ((ausnahme fest alt ha).mp neu)

end Motor

/-- Die Absenkung einer von zwei gleichen aktiven Spitzen lässt
die unveränderte Bahn gewinnen. Das Beispiel prüft die Ranglogik,
es behauptet keine solche Absenkung im aufgenommenen Versuch. -/
theorem gegenbeispiel :
    let r : Bool → ℕ := fun _ => 1
    let s : Bool → ℕ := fun i => if i then 1 else 0
    pause r ∧ ¬ stille r ∧ gleichstand r ∧ nur r s false ∧
      s false < r false ∧ sieg s true ∧ s true = r true := by
  unfold pause stille gleichstand nur sieg
  decide

end Research.CopyPause
