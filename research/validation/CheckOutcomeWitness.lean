import Mathlib

/-!
H207. Eine nachträgliche Kombination eigener Enter-Rückmeldungen aus
zwei H199-Verläufen. Die Zeitfolge wurde keinem Netz im Gast vorgelegt.
Geprüft wird die lokale Antwort auf Y nach dem jeweiligen Lernschritt,
ohne weitere Kopie und ohne weiteres Lernen.

Die Häufigkeiten stammen aus setup-H205/results.json. Von links nach
rechts stehen die fünf Bits für die globalen Trainingsfenster 32, 169,
237, 48, 49. Die Fenster 169 und 237 stammen aus reset, die übrigen
aus view. Jede Zeile enthält die Anzahlen außerhalb und innerhalb von
templates.Y. Die Aggregation aus den privaten Daten ist eine externe
Messannahme. Die Rechnung nutzt keine individuellen Kontaktkennungen.
-/
namespace Research.OutcomeWitness

abbrev Profil := Fin 32
abbrev Zeit := Fin 5

structure Gruppe where
  bits : Profil
  ausserhalb : ℕ
  innerhalb : ℕ

def daten : List Gruppe := [
  ⟨0b00000, 541,   1⟩,
  ⟨0b00010,   2,   0⟩,
  ⟨0b00100,  21,   0⟩,
  ⟨0b01000,  20,   0⟩,
  ⟨0b01100, 197,   0⟩,
  ⟨0b10000,   2,   0⟩,
  ⟨0b10010,  13,   8⟩,
  ⟨0b10011,   0, 127⟩,
  ⟨0b10110,   1,   2⟩,
  ⟨0b10111,   0,  11⟩,
  ⟨0b11000,   2,   0⟩,
  ⟨0b11010,   0,   3⟩,
  ⟨0b11011,   0,  11⟩,
  ⟨0b11110,   3,   0⟩,
  ⟨0b11111,   0,  59⟩]

def folge : List Zeit := [0, 1, 2, 3, 4]
def bit (p : Profil) (t : Zeit) := p.val.testBit (4 - t.val)

theorem umfang :
    (daten.map Gruppe.bits).Nodup ∧ daten.length = 15 ∧
    (daten.map Gruppe.ausserhalb).sum = 802 ∧ (daten.map Gruppe.innerhalb).sum = 222 ∧
    (folge.map fun t => (daten.map fun g =>
      if bit g.bits t then g.ausserhalb + g.innerhalb else 0).sum) =
        [242, 295, 294, 240, 208] := by
  decide +kernel

structure Kontakt where
  w : ℕ
  leitet : Bool

def start : List (Gruppe × Kontakt) := daten.map fun g => (g, ⟨0, false⟩)

/-- Die Entscheidung über frühe Leitung gilt für die ganze Zelle
und verwendet ausschließlich Gewichte vor dem Schritt. Die lokale
Regel erhält nur diese Freigabe, das aktuelle Bit und den Altzustand. -/
def lernen (frei x : Bool) (s : Kontakt) : Kontakt :=
  let w := if x then min 4 (s.w + 1) else s.w - 1
  ⟨w, decide (2 ≤ w ∨ (w = 1 ∧ (frei = true ∨ s.leitet = true)))⟩

def freigabe (basis : Bool) (zs : List (Gruppe × Kontakt)) :=
  basis || !(zs.any fun z =>
    decide (0 < z.1.ausserhalb + z.1.innerhalb ∧ 2 ≤ z.2.w))

def schritt (basis : Bool) (zs : List (Gruppe × Kontakt)) (t : Zeit) :=
  let frei := freigabe basis zs
  zs.map fun z => (z.1, lernen frei (bit z.1.bits t) z.2)

section Expansion

/-- Aus den Häufigkeiten entstehen rechnerische Einzelkontakte.
Das zweite Feld markiert Y ausschließlich für die Auswertung. -/
abbrev Einzel := Profil × Bool × Kontakt

def einzeln (zs : List (Gruppe × Kontakt)) : List Einzel :=
  zs.flatMap fun z =>
    List.replicate z.1.ausserhalb (z.1.bits, false, z.2) ++
    List.replicate z.1.innerhalb (z.1.bits, true, z.2)

def einzelnFrei (basis : Bool) (es : List Einzel) :=
  basis || !(es.any fun e => decide (2 ≤ e.2.2.w))

def einzelnSchritt (basis : Bool) (es : List Einzel) (t : Zeit) :=
  let frei := einzelnFrei basis es
  es.map fun e => (e.1, e.2.1, lernen frei (bit e.1 t) e.2.2)

theorem schalter (basis : Bool) (zs : List (Gruppe × Kontakt)) :
    einzelnFrei basis (einzeln zs) = freigabe basis zs := by
  unfold einzelnFrei freigabe einzeln
  rw [List.any_flatMap]
  congr 2
  refine List.any_congr rfl fun z => ?_
  simp only [List.any_append, List.any_replicate]
  by_cases ha : z.1.ausserhalb = 0 <;> by_cases hi : z.1.innerhalb = 0 <;>
    simp [ha, hi, Nat.pos_of_ne_zero]

theorem schrittgleich (basis : Bool) (zs : List (Gruppe × Kontakt)) (t : Zeit) :
    einzelnSchritt basis (einzeln zs) t = einzeln (schritt basis zs t) := by
  unfold einzelnSchritt schritt
  rw [schalter]
  simp only [einzeln, List.map_flatMap, List.flatMap_map, List.map_append, List.map_replicate]

theorem verlauf (basis : Bool) (zs : List (Gruppe × Kontakt)) (ts : List Zeit) :
    ts.foldl (einzelnSchritt basis) (einzeln zs) = einzeln (ts.foldl (schritt basis) zs) := by
  induction ts generalizing zs with
  | nil => rfl
  | cons t ts ih => rw [List.foldl_cons, schrittgleich, ih, List.foldl_cons]

def zaehle (zs : List (Gruppe × Kontakt)) (f : Bool → Kontakt → ℕ) :=
  (zs.map fun z => z.1.ausserhalb * f false z.2 + z.1.innerhalb * f true z.2).sum

theorem zaehlung (zs : List (Gruppe × Kontakt)) (f : Bool → Kontakt → ℕ) :
    ((einzeln zs).map fun e => f e.2.1 e.2.2).sum = zaehle zs f := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    unfold einzeln zaehle at *
    simp only [List.flatMap_cons, List.map_append, List.map_replicate,
      List.sum_append, List.sum_replicate_nat, List.map_cons, List.sum_cons, ih]

end Expansion

section Antwort

/-- Spalten sind gemeinsame Kontakte, zusätzliche Kontakte, fehlende
Kontakte, Gesamtzahl der Abweichungen und Antrieb ohne Kopie. -/
abbrev Befund := ℕ × ℕ × ℕ × ℕ × ℤ

def antwort (zaehler : (Bool → Kontakt → ℕ) → ℕ) : Befund :=
  let gut := zaehler fun y s => if y && s.leitet then 1 else 0
  let extra := zaehler fun y s => if !y && s.leitet then 1 else 0
  let fehlt := zaehler fun y s => if y && !s.leitet then 1 else 0
  let d := extra + fehlt
  (gut, extra, fehlt, d, ((gut + fehlt : ℕ) : ℤ) - 16 * d)

def tabelle (basis : Bool) :=
  (folge.scanl (schritt basis) start).map fun zs => antwort (zaehle zs)

theorem grundregel :
    tabelle true = [
      (0, 0, 222, 222, -3330), (221, 21, 1, 22, -130),
      (73, 222, 149, 371, -5714), (86, 224, 136, 360, -5538),
      (221, 216, 1, 217, -3250), (213, 4, 9, 13, 14)] := by
  decide +kernel

theorem vorlaeufig :
    tabelle false = [
      (0, 0, 222, 222, -3330), (221, 21, 1, 22, -130),
      (73, 222, 149, 371, -5714), (73, 202, 149, 351, -5394),
      (86, 201, 136, 337, -5170), (213, 4, 9, 13, 14)] := by
  decide +kernel

theorem schaltfolge :
    ((folge.scanl (schritt false) start).map (freigabe false)).take 5 =
      [true, true, false, false, false] := by
  decide +kernel

/-- Über alle 1024 Kontakte ergeben beide Regeln 13 Abweichungen.
Der Antrieb 14 überschreitet die lokale Schwelle 8. Das ist ein
Existenzbeleg für die angegebene Reihenfolge, keine Häufigkeitsaussage. -/
theorem zeuge (basis : Bool) :
    let es := folge.foldl (einzelnSchritt basis) (einzeln start)
    let wert := antwort fun f => (es.map fun e => f e.2.1 e.2.2).sum
    es.length = 1024 ∧ wert = (213, 4, 9, 13, 14) ∧ 8 ≤ wert.2.2.2.2 := by
  dsimp only
  rw [verlauf]
  simp only [zaehlung]
  cases basis <;> decide +kernel

end Antwort
end Research.OutcomeWitness
