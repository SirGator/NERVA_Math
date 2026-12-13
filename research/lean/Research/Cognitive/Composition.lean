import Research.Goals

/-! # Grob- und Feincodes sowie ein Test auf logische Rekombination -/

namespace Research

variable {Obs : Type}

/-- Zwei Abfragemodi für dasselbe kartesische Reizfeld.
Die letzte Koordinate bezeichnet die Form, die mittlere die Farbe. -/
abbrev Grid (Obs : Type) := (Bool × Bool × Bool) ↪ Obs

/-- Der Grobcode trennt die Klassen unabhängig von der Variante. Der
Feincode unterscheidet innerhalb beider Klassen die beiden Varianten. -/
def HierarchyAt (s : System Obs) (g : Grid Obs) (gap : ℝ) (st : s.State) : Prop :=
  (∀ c, s.respond st (g (false,c,false)) = s.respond st (g (false,c,true))) ∧
  gap ≤ |s.respond st (g (false,false,false)) - s.respond st (g (false,true,false))| ∧
  ∀ c, gap ≤ |s.respond st (g (true,c,false)) - s.respond st (g (true,c,true))|

def G10 (s : System Obs) (g : Grid Obs) (gap : ℝ) : Prop :=
  0 < gap ∧ ∃ st, s.Reachable st ∧ HierarchyAt s g gap st

/-- G17 prüft XOR als minimale nichtadditive Aufgabe. Beide Bausteine
wurden einzeln erworben. Keine der vier gemeinsamen Proben kam vor. -/
def G17 (s : System Obs) (left right : Obs) (probe : (Bool × Bool) ↪ Obs)
    (margin : ℝ) : Prop :=
  0 < margin ∧ left ≠ right ∧ ∃ train : List Obs, left ∈ train ∧ right ∈ train ∧
    (∀ p, probe p ∉ train) ∧
    (∀ o ∈ [left, right], margin ≤ |s.respond (s.run train) o - s.respond s.initial o|) ∧
    (∃ p, s.respond s.initial (probe p) = 0) ∧
    ∀ x y, if xor x y then margin ≤ s.respond (s.run train) (probe (x,y))
      else s.respond (s.run train) (probe (x,y)) ≤ -margin

end Research
