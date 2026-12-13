import Mathlib

/-!
H176. A und B stehen für zwei Breiten des XFCE-Menüs. Für einen
einzelnen Kontakt besteht jede Beobachtung aus dem vorherigen Bildwert
x und der aktuellen Erregung z. Die Rechnung hält alle ausdrücklich
angegebenen Paare fest. Ob sie bei einer neuen Vorführung wieder
auftreten, ist eine Messfrage. Aussagen über eine Tastenwahl oder
die Bedeutung einer Anweisung folgen aus den Gleichungen allein nicht.
-/
namespace Research.PanelCourse

abbrev Folge := List (ℤ × ℤ)

def n (p : Folge) : ℤ := p.length
def sx (p : Folge) := (p.map Prod.fst).sum
def sz (p : Folge) := (p.map Prod.snd).sum
def sxz (p : Folge) := (p.map fun a => a.1 * a.2).sum
def C (p : Folge) := n p * sxz p - sx p * sz p
def Y (p : Folge) (q : ℤ) := n p * q - sx p

/-- Die Umordnung ganzer Paare erhält beide Größen für jede Abfrage. -/
theorem umordnung {p p' : Folge} (h : p.Perm p') :
    C p = C p' ∧ ∀ q, Y p q = Y p' q := by
  unfold C Y n sx sz sxz
  rw [h.length_eq, (h.map Prod.fst).sum_eq, (h.map Prod.snd).sum_eq,
    (h.map fun a => a.1 * a.2).sum_eq]
  exact ⟨rfl, fun _ => rfl⟩

/-- Genau ein verzögerter Eingang wechselt von x zu x'. Die
Erregung z und die Paare vor und nach ihm bleiben gleich. -/
theorem ein_rand (vor nach : Folge) (x x' z q : ℤ) :
    let p := vor ++ (x,z) :: nach
    let p' := vor ++ (x',z) :: nach
    C p' - C p = (x' - x) * (n p * z - sz p) ∧
      Y p' q - Y p q = x - x' := by
  simp [C, Y, n, sx, sz, sxz]
  ring

/-- Beim Eintritt in einen Block steht sein erster Bildwert noch aus.
Der letzte Bildwert wird an den folgenden Block weitergereicht. -/
structure Block where
  z : ℤ
  innen : Folge
  ende : ℤ

def mitRand (a : Block) (x : ℤ) : Folge := (x,a.z) :: a.innen

/-- Zwei Randpaare dürfen unabhängig geändert werden. Die Vorzeichen
der beiden Koeffizienten hängen von der jeweiligen Anfangserregung ab. -/
theorem zwei_raender (vor : Folge) (a b : Block) (x x' y y' q : ℤ) :
    let p := vor ++ mitRand a x ++ mitRand b y
    let p' := vor ++ mitRand a x' ++ mitRand b y'
    C p' - C p = (x' - x) * (n p * a.z - sz p) + (y' - y) * (n p * b.z - sz p) ∧
      Y p' q - Y p q = (x - x') + (y - y') := by
  simp [C, Y, n, sx, sz, sxz, mitRand]
  constructor <;> ring

/-- v ist das vor dem ersten Block gespeicherte Bild. Beide Kurse
beginnen nach derselben Vorgeschichte vor. -/
def kurs (vor : Folge) (v : ℤ) (a b : Block) : Folge :=
  vor ++ mitRand a v ++ mitRand b a.ende

/-- Beim Übergang von AB zu BA erhält A den Endwert von B anstelle
von v, während B nun mit v beginnt. Nach Austausch der beiden
Randwerte werden ausschließlich vollständige Paare umgeordnet. -/
theorem tausch (vor : Folge) (v q : ℤ) (a b : Block) :
    let ab := kurs vor v a b
    let ba := kurs vor v b a
    C ba - C ab =
        (b.ende - v) * (n ab * a.z - sz ab) + (v - a.ende) * (n ab * b.z - sz ab) ∧
      Y ba q - Y ab q = a.ende - b.ende := by
  have perm : (vor ++ mitRand a b.ende ++ mitRand b v).Perm (kurs vor v b a) := by
    rw [kurs, List.append_assoc, List.append_assoc]
    exact List.Perm.append_left vor List.perm_append_comm
  obtain ⟨hc, hy⟩ := umordnung perm
  obtain ⟨dc, dy⟩ := zwei_raender vor a b v b.ende a.ende v q
  rw [hc] at dc
  rw [hy] at dy
  exact ⟨dc, dy.trans (by ring)⟩

/-- Gleichheit beider Endwerte ist für Y notwendig. Sie allein
genügt für C nur bei gleichem Anfangsreiz oder gleicher Anfangserregung. -/
theorem gleich_iff (vor : Folge) (v q : ℤ) (a b : Block) :
    (C (kurs vor v b a) = C (kurs vor v a b) ∧
      Y (kurs vor v b a) q = Y (kurs vor v a b) q) ↔
      a.ende = b.ende ∧ (a.ende = v ∨ a.z = b.z) := by
  obtain ⟨dc, dy⟩ := tausch vor v q a b
  rw [and_comm, ← sub_eq_zero, dy, sub_eq_zero]
  refine and_congr_right fun h => ?_
  have hn : n (kurs vor v a b) ≠ 0 := by
    simp [kurs, n, mitRand]
    omega
  rw [← h] at dc
  rw [← sub_eq_zero, dc, show ∀ m s : ℤ,
      (a.ende - v) * (m * a.z - s) + (v - a.ende) * (m * b.z - s) =
        (a.ende - v) * (m * (a.z - b.z)) from by intros; ring]
  simp [mul_eq_zero, hn, sub_eq_zero]

/-- Ein rechnerisches Beispiel mit zwei gleich langen Blöcken.
Trotz gleicher Endwerte wechselt C sein Vorzeichen. -/
theorem beispiel :
    let a : Block := ⟨2, [], 1⟩
    let b : Block := ⟨5, [], 1⟩
    C (kurs [] 0 a b) = 3 ∧ C (kurs [] 0 b a) = -3 ∧
    Y (kurs [] 0 a b) 1 = 1 ∧ Y (kurs [] 0 b a) 1 = 1 := by
  decide

/-- Bei gleich gewichteten Bedingungen ist der Kontrast doppelt so
groß wie die Differenz der Mittelwerte gemischter und wiederholter Kurse. -/
def kontrast (aa ab bb ba : ℤ) := ab + ba - aa - bb

/-- Genau die Tabellen mit Kontrast null lassen sich als Summe zweier
Beiträge beschreiben, die je nur von einer Unterrichtsposition abhängen. -/
theorem additiv_iff (aa ab bb ba : ℤ) :
    kontrast aa ab bb ba = 0 ↔
      ∃ a₁ b₁ a₂ b₂ : ℤ, aa = a₁ + a₂ ∧ ab = a₁ + b₂ ∧
        bb = b₁ + b₂ ∧ ba = b₁ + a₂ := by
  unfold kontrast
  constructor
  · intro h
    exact ⟨0, ba - aa, aa, ab, by omega⟩
  · rintro ⟨_, _, _, _, h₁, h₂, h₃, h₄⟩
    omega

/-- Für dieselbe Abfrage hebt sich der Kontrast von Y auf. -/
theorem kontrast_Y (vor : Folge) (v q : ℤ) (a b : Block) :
    let y := fun x z => Y (kurs vor v x z) q
    kontrast (y a a) (y a b) (y b b) (y b a) = 0 := by
  simp [kontrast, kurs, mitRand, Y, n, sx]
  ring

/-- Bei gleich langen Blöcken enthält der Kontrast von C ein Produkt
der Summendifferenzen und einen Beitrag der Endwertdifferenz.
Ein Kontrast ungleich null belegt daher für sich keinen Übergangseffekt. -/
theorem kontrast_C (vor : Folge) (v : ℤ) (a b : Block)
    (gleich : a.innen.length = b.innen.length) :
    let c := fun x z => C (kurs vor v x z)
    let dx := sx (mitRand a v) - sx (mitRand b v)
    let dz := sz (mitRand a v) - sz (mitRand b v)
    kontrast (c a a) (c a b) (c b b) (c b a) =
      2 * dx * dz + (a.ende - b.ende) * (dz - n (kurs vor v a b) * (a.z - b.z)) := by
  simp [kontrast, kurs, mitRand, C, n, sx, sz, sxz, gleich]
  ring

end Research.PanelCourse
