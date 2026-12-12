import Mathlib

/-!
H155. Ein Anker enthält den Code seines 2×2-Feldes mit hellem Außenrand.
Bei einem gerichteten Paar müssen beide Anker im Bild liegen. Ein
fehlender zweiter Anker trägt auch zum Paar (0,0) nichts bei.
-/
namespace Research.OrderedFields
open Equiv

abbrev Code := Fin 16
variable {P : Type} [Fintype P]

def muster (next : P → Option P) (X : P → Code) (p : P) :=
  (next p).map (fun q => (X p, X q))

def paare (next : P → Option P) (X : P → Code) (c : Code × Code) :=
  ∑ p, if muster next X p = some c then (1 : ℕ) else 0

def einzeln (X : P → Code) (c : Code) :=
  ∑ p, if X p = c then (1 : ℕ) else 0

def signal (n : ℕ) := min 255 (Nat.sqrt (16 * n))

/-- Die Bijektion der Paaranfänge darf vom betrachteten Abstand abhängen. -/
theorem transport (next : P → Option P) (X Y : P → Code) (e : Perm P)
    (h : ∀ p, muster next Y p = muster next X (e p)) :
    paare next Y = paare next X := by
  funext c
  simp only [paare, h]
  exact Equiv.sum_comp e fun p => if muster next X p = some c then (1 : ℕ) else 0

/-- Eine gemeinsame Umnummerierung genügt, wenn sie die gerichtete
Nachbarschaft einschließlich des Bildrandes bewahrt. -/
theorem nachbarn (next : P → Option P) (X Y : P → Code) (e : Perm P)
    (felder : ∀ p, Y p = X (e p)) (rand : ∀ p, next (e p) = (next p).map e) :
    paare next Y = paare next X := by
  apply transport next X Y e
  intro p
  cases h : next p <;> simp [muster, rand, h, felder]

theorem quantisiert (next : P → Option P) (X Y : P → Code)
    (h : paare next X = paare next Y) :
    signal ∘ paare next X = signal ∘ paare next Y := by rw [h]

theorem deckel (n : ℕ) : signal n ≤ 255 := min_le_left _ _

theorem verluste : signal 4 = signal 5 ∧ signal 4065 = 255 ∧ signal 5000 = 255 := by
  decide +kernel

/-! Die ersten zwei Zeilen tragen je ein dunkles Pixel. Die Spalten
m und 2m werden vertauscht. Die übrigen Zeilen sind hell. Die
Beispiele sind konstruierte Raster, keine Aussagen über Gastbilder,
gelesenen Text oder motorische Entscheidungen. -/

abbrev Ort (w h : ℕ) := Fin h × Fin w

def feld (oben unten y x : ℕ) : Code :=
  if y > 1 then 0 else
  (if y = 0 ∧ x = oben then 1 else 0) +
  (if y = 0 ∧ x+1 = oben then 2 else 0) +
  (if x = unten then (if y = 0 then 4 else 1) else 0) +
  (if x+1 = unten then (if y = 0 then 8 else 2) else 0)

def A (m w h : ℕ) (p : Ort w h) := feld m (2*m) p.1 p.2
def B (m w h : ℕ) (p : Ort w h) := feld (2*m) m p.1 p.2

def ost {w h : ℕ} (d : ℕ) (p : Ort w h) : Option (Ort w h) :=
  if ok : p.2.val + d < w then some (p.1, ⟨p.2.val + d, ok⟩) else none

def sued {w h : ℕ} (d : ℕ) (p : Ort w h) : Option (Ort w h) :=
  if ok : p.1.val + d < h then some (⟨p.1.val + d, ok⟩, p.2) else none

/-- Beide möglichen Umgebungen reichen bis zu d Spalten nach links
und noch eine Spalte weiter wegen der Breite des einzelnen Feldes. -/
private def tausch (m d x : ℕ) :=
  if x ≤ m ∧ m ≤ x+d+1 then x+m else
  if x ≤ 2*m ∧ 2*m ≤ x+d+1 then x-m else x

private theorem innen (m d x w : ℕ) (hw : 3*m ≤ w) (hx : x < w) : tausch m d x < w := by
  unfold tausch
  split_ifs <;> omega

private def umordnen (m d w h : ℕ) (hw : 3*m ≤ w) (hd : d+2 ≤ m) : Perm (Ort w h) :=
  let f : Ort w h → Ort w h := fun p => (p.1, ⟨tausch m d p.2, innen m d _ w hw p.2.isLt⟩)
  have inv : Function.Involutive f := by
    intro p
    refine Prod.ext rfl (Fin.ext ?_)
    change tausch m d (tausch m d p.2) = p.2.val
    unfold tausch
    split_ifs <;> omega
  ⟨f, f, inv, inv⟩

private theorem gueltig (m d x i w : ℕ) (hw : 3*m ≤ w) (hd : d+2 ≤ m) (hi : i ≤ d) :
    tausch m d x + i < w ↔ x+i < w := by
  unfold tausch
  split_ifs <;> omega

/-- Dieselbe Umordnung der Anfangspunkte passt für das ganze Teilwort
von 0 bis d einschließlich. -/
private theorem teilwort (m d x y i : ℕ) (hd : d+2 ≤ m) (hi : i ≤ d) :
    feld (2*m) m y (x+i) = feld m (2*m) y (tausch m d x + i) := by
  have oben (j : ℕ) (hj : i ≤ j) (hj' : j ≤ i+1) :
      x+j = 2*m ↔ tausch m d x + j = m := by
    unfold tausch
    split_ifs <;> omega
  have unten (j : ℕ) (hj : i ≤ j) (hj' : j ≤ i+1) :
      x+j = m ↔ tausch m d x + j = 2*m := by
    unfold tausch
    split_ifs <;> omega
  simp only [feld, Nat.add_assoc, oben i le_rfl (by omega), oben (i+1) (by omega) le_rfl,
    unten i le_rfl (by omega), unten (i+1) (by omega) le_rfl]

theorem einzeln_gleich (m w h : ℕ) (hw : 3*m ≤ w) (hm : 2 ≤ m) : einzeln (B m w h) = einzeln (A m w h) := by
  have e : ∀ p, B m w h p = A m w h (umordnen m 0 w h hw hm p) := fun p =>
    teilwort m 0 p.2 p.1 0 hm le_rfl
  funext c
  simp only [einzeln, e]
  exact Equiv.sum_comp (umordnen m 0 w h hw hm) fun p => if A m w h p = c then (1 : ℕ) else 0

theorem ausser_reichweite (m d w h : ℕ) (hw : 3*m ≤ w) (hd : d+2 ≤ m) :
    paare (ost d) (B m w h) = paare (ost d) (A m w h) := by
  apply transport _ _ _ (umordnen m d w h hw hd)
  intro p
  have hv := gueltig m d p.2 d w hw hd le_rfl
  by_cases ok : p.2.val+d < w
  · have h₀ := teilwort m d p.2 p.1 0 hd (Nat.zero_le _)
    simp only [Nat.add_zero] at h₀
    have h₁ := teilwort m d p.2 p.1 d hd le_rfl
    simp [muster, ost, umordnen, ok, hv.mpr ok, A, B, h₀, h₁]
  · simp [muster, ost, umordnen, ok, mt hv.mp ok]

/-- Jede senkrechte Kante bleibt beim Tausch der ganzen Spalten
erhalten. Dazu genügt die horizontale Umordnung für d = 0. -/
theorem senkrecht (m d w h : ℕ) (hw : 3*m ≤ w) (hm : 2 ≤ m) :
    paare (sued d) (B m w h) = paare (sued d) (A m w h) := by
  apply nachbarn _ _ _ (umordnen m 0 w h hw hm)
  · exact fun p => teilwort m 0 p.2 p.1 0 hm le_rfl
  · intro p
    by_cases ok : p.1.val + d < h <;> simp [sued, umordnen, ok]

/-- Bei m=98 bleiben selbst alle Abstände von H155 auf einem
1280×800-Raster in beiden Richtungen blind für den Tausch. -/
theorem weit (d : ℕ) (hi : d ≤ 96) :
    B 98 1280 800 ≠ A 98 1280 800 ∧
    paare (ost d) (B 98 1280 800) = paare (ost d) (A 98 1280 800) ∧
    paare (sued d) (B 98 1280 800) = paare (sued d) (A 98 1280 800) := by
  refine ⟨fun h => ?_, ausser_reichweite 98 d _ _ (by decide) (by omega),
    senkrecht 98 d _ _ (by decide) (by decide)⟩
  have t := congrFun h (0,98)
  exact (by decide +kernel : B 98 1280 800 (0,98) ≠ A 98 1280 800 (0,98)) t

/-- In 16 Spalten mit Markierungen bei 5 und 10 stimmen alle
Einzelzahlen und alle kürzeren horizontalen Paarzahlen überein.
Abstand 4 verbindet erstmals zwei verschiedene Markierungen. -/
theorem nah :
    einzeln (B 5 16 2) = einzeln (A 5 16 2) ∧
    (∀ d : ℕ, d < 4 → paare (ost d) (B 5 16 2) = paare (ost d) (A 5 16 2)) ∧
    signal (paare (ost 4) (A 5 16 2) (1,8)) = 4 ∧
    signal (paare (ost 4) (B 5 16 2) (1,8)) = 0 ∧
    signal (paare (ost 4) (A 5 16 2) (4,2)) = 0 ∧
    signal (paare (ost 4) (B 5 16 2) (4,2)) = 4 := by
  refine ⟨einzeln_gleich 5 16 2 (by decide) (by decide),
    fun d _ => ausser_reichweite 5 d 16 2 (by decide) (by omega), ?_⟩
  decide +kernel

end Research.OrderedFields
