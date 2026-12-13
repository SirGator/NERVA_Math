import Mathlib

/-!
H212. Die Motorik erhält je Fenster alle Kernankünfte, die Zeitlage
und lokale Impulse als festgehaltene Eingabe. Eine Ausgangssperre
betrifft die Tastatur. Die Zellen rechnen auch dann weiter.
Die Auslesefunktion darf die Zellen gemeinsam vergleichen.
Die Annahme gemeinsamer Folgeeingaben endet spätestens mit der
ersten physischen Abweichung. Sie ist im Versuch eigens zu prüfen.
-/
namespace Research.RelayHistory

variable {P S I K : Type}

/-- Ein kompletter lokaler Motorzustand pro Port. -/
def schritt (f : P → S → I → S) (s : P → S) (x : P → I) : P → S :=
  fun p => f p (s p) (x p)

variable (f : P → S → I → S)

theorem lokal (s t : P → S) (xs : List (P → I)) (p : P) (h : s p = t p) :
    xs.foldl (schritt f) s p = xs.foldl (schritt f) t p := by
  induction xs generalizing s t with
  | nil => exact h
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons]
    apply ih
    simp [schritt, h]

/-- Austausch nur des betroffenen Eingangs im gesperrten Fenster.
Mit gleichem Anfang und Restverlauf stimmen alle Motorzustände
mit dem Partner überein, auch die Zwischenstände. -/
theorem austausch [DecidableEq P] (s : P → S) (x y : P → I) (p : P)
    (h : ∀ q, q ≠ p → x q = y q) (xs : List (P → I)) :
    (Function.update x p (y p) :: xs).scanl (schritt f) s =
    (y :: xs).scanl (schritt f) s := by
  have eq : Function.update x p (y p) = y := by
    funext q
    by_cases hq : q = p
    · simp [hq]
    · simpa [hq] using h q hq
  rw [eq]

/-- Sind die anderen Eingänge gleich und fällt die spätere Wahl
anders aus, muss genau dieser Port den Unterschied über jeden Schnitt
des gemeinsamen Restverlaufs bewahrt haben. Die Wahl darf vom ganzen
Zustand und einem weiteren identischen Eingabefenster abhängen. -/
theorem spur (s : P → S) (x y : P → I) (p : P)
    (h : ∀ q, q ≠ p → x q = y q)
    (vor nach : List (P → I)) (wahl : (P → S) → K)
    (anders : wahl ((vor ++ nach).foldl (schritt f) (schritt f s x)) ≠
              wahl ((vor ++ nach).foldl (schritt f) (schritt f s y))) :
    ∀ q, vor.foldl (schritt f) (schritt f s x) q ≠
         vor.foldl (schritt f) (schritt f s y) q ↔ q = p := by
  have gleich (q : P) (hq : q ≠ p) :
      vor.foldl (schritt f) (schritt f s x) q =
      vor.foldl (schritt f) (schritt f s y) q :=
    lokal f _ _ _ _ (by simp [schritt, h q hq])
  intro q
  constructor
  · intro hn
    by_contra hq
    exact hn (gleich q hq)
  · rintro rfl he
    have eq : vor.foldl (schritt f) (schritt f s x) =
        vor.foldl (schritt f) (schritt f s y) := by
      funext a
      by_cases ha : a = q
      · exact ha.symm ▸ he
      · exact gleich a ha
    apply anders
    rw [List.foldl_append, List.foldl_append, eq]

/-- Gleiche Impulszahlen allein reichen zum Ausschluss einer Spur
nicht aus. Ein explizites Beispiel mit stummem Zwischenfenster. -/
def feuert (strom : ℕ) (eingang : ℕ) : Bool := decide (6 ≤ strom + eingang)

example : feuert 5 0 = false ∧ feuert 3 0 = false ∧
    feuert 5 1 = true ∧ feuert 3 1 = false := by decide

end Research.RelayHistory
