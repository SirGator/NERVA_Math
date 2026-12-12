import Mathlib

/-!
H158. Ein Satz fester Lernzähler gehört zu einer lokalen Zelle i.
Die Bilder sind ganzzahlige Kontaktwerte nach der Quantisierung.
Nur der Zeitpunkt der Ablesung variiert. Eine gemeinsame Änderung
der Kontaktwerte ist stärker als die Annahme desselben sichtbaren
Buchstabens in zwei verschiedenen Bildern. Für die Gleichheit der
Strombeiträge genügt Gleichheit nach Projektion auf C.
-/
namespace Research.ContextLag

abbrev Bild (J : Type) := J → ℤ

structure Zaehler (J : Type) where
  n : ℕ
  sx : Bild J
  sz : ℤ
  sxz : Bild J

variable {J : Type} [Fintype J]

def C (s : Zaehler J) : Bild J := fun j => s.n * s.sxz j - s.sx j * s.sz
def dot (u v : Bild J) := ∑ j, u j * v j
def D (s : Zaehler J) (x : Bild J) :=
  dot (C s) (fun j => (s.n : ℤ) * x j - s.sx j)

/-- Die Zentrierung verschwindet aus der Differenz, während der
Koeffizient weiterhin von der vollständigen Lerngeschichte abhängt. -/
theorem differenz (s : Zaehler J) (x y : Bild J) :
    D s y - D s x = (s.n : ℤ) * dot (C s) (y - x) := by
  simp only [D, dot, Pi.sub_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem verschiebung (s : Zaehler J) (x u : Bild J) :
    D s (x + u) = D s x + (s.n : ℤ) * dot (C s) u := by
  have h := differenz s x (x + u)
  rw [add_sub_cancel_left] at h
  omega

/-- Der Abstand der beiden Ströme bleibt bei gemeinsamer Verschiebung
gleich. Trotzdem kann der Vergleich mit null beide gleich einstufen. -/
theorem abstand (s : Zaehler J) (x y u : Bild J) :
    D s (y + u) - D s (x + u) = D s y - D s x := by
  rw [verschiebung, verschiebung]
  omega

def faktor (a : ℤ) : ℕ := if a < 0 then 56 else 63

/-- Die langsame Abklingrate umfasst den Grenzfall null. Strikt
positive Ströme auf beiden Seiten verlangen eine strikte Ungleichung. -/
theorem grenze (a b d : ℤ) (ha : a < 0) (hb : 0 < b) (hd : 0 ≤ d) :
    faktor a ≠ faktor b ∧
    (faktor (a+d) = faktor (b+d) ↔ -a ≤ d) ∧
    (0 < a+d ∧ 0 < b+d ↔ -a < d) := by
  unfold faktor
  split_ifs <;> omega

/-- Zu Beginn liefert das letzte gespeicherte Unterrichtsbild den
Eingang. Danach wird immer das jeweils vorherige Bild abgelesen. -/
def verzoegert (s : Zaehler J) (alt : Bild J) (X : ℕ → Bild J) : ℕ → ℕ
  | 0 => faktor (D s alt)
  | t+1 => faktor (D s (X t))

/-- Das vor der Vorlage sichtbare Bild trennt die Aufträge.
Bei einem hinreichend großen gemeinsamen Beitrag verschwindet
die Trennung sofort im aktuellen Eingang und ein Bild später
auch in der verzögerten Ablesung. -/
theorem vorlage (s : Zaehler J) (alt : Bild J) (X Y : ℕ → Bild J) (t : ℕ) (d : ℤ)
    (hx : D s (X t) < 0) (hy : 0 < D s (Y t))
    (xa : (s.n : ℤ) * dot (C s) (X (t+1) - X t) = d)
    (ya : (s.n : ℤ) * dot (C s) (Y (t+1) - Y t) = d)
    (gross : -D s (X t) ≤ d) :
    faktor (D s (X (t+1))) = faktor (D s (Y (t+1))) ∧
    verzoegert s alt X (t+1) ≠ verzoegert s alt Y (t+1) ∧
    verzoegert s alt X (t+2) = verzoegert s alt Y (t+2) := by
  have h := grenze (D s (X t)) (D s (Y t)) d hx hy (by omega)
  have gleich : faktor (D s (X (t+1))) = faktor (D s (Y (t+1))) := by
    have x := sub_eq_iff_eq_add'.mp ((differenz s (X t) (X (t+1))).trans xa)
    have y := sub_eq_iff_eq_add'.mp ((differenz s (Y t) (Y (t+1))).trans ya)
    rw [x,y]
    exact h.2.1.mpr gross
  exact ⟨gleich, h.1, gleich⟩

/-- Die verzögerte Trennung selbst braucht keine Annahme über den
Buchstaben oder seine Wirkung auf die zwei verschiedenen Bilder. -/
theorem vorher (s : Zaehler J) (alt : Bild J) (X Y : ℕ → Bild J) (t : ℕ)
    (hx : D s (X t) < 0) (hy : 0 ≤ D s (Y t)) :
    verzoegert s alt X (t+1) = 56 ∧ verzoegert s alt Y (t+1) = 63 := by
  simp [verzoegert, faktor, hx, not_lt.mpr hy]

/-- Rechenprobe für die angegebenen Strompaare w und x. Die Zahlen
selbst stammen aus der Messung und werden hier nicht hergeleitet. -/
theorem zahlen :
    (338750752 : ℤ) - (-3861434336) = 4200185088 ∧
    (453225072 : ℤ) - (-3631453584) = 4084678656 ∧
    faktor (-3861434336) = 56 ∧ faktor 338750752 = 63 ∧
    faktor (-3631453584) = 56 ∧ faktor 453225072 = 63 := by
  decide +kernel

/-- Ohne Anfangsladung und ohne auffrischenden Impuls erreicht den
Motor über diese Verbindung in jedem Takt null. Unterschiedliche
Faktoren garantieren daher keine unterschiedlichen Motorimpulse. -/
def ohne_impuls (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => k t * ohne_impuls k t / 64

theorem leer (k : ℕ → ℕ) (t : ℕ) : ohne_impuls k t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ohne_impuls, ih]

theorem gleicher_motor {Antwort : Type} (motor : (ℕ → ℕ) → Antwort) :
    motor (ohne_impuls (fun _ => 56)) = motor (ohne_impuls (fun _ => 63)) := by
  exact congrArg motor (funext fun t => (leer _ t).trans (leer _ t).symm)

end Research.ContextLag
