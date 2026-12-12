import Mathlib

/-!
H157. Die Komponenten sind bereits quantisierte Paarhäufigkeiten.
R vertauscht die beiden Codes innerhalb jeder Gruppe. Es gibt keine
erneute Quantisierung. Die lokalen Erregungen z bleiben vorgegeben.
Die Rechnung in ganzen Zahlen beschreibt keine Umkehr eines Bildes
und keine Änderung der neuronalen Dynamik.
-/
namespace Research.PairReversal
open Equiv

abbrev Kanal := Fin 16 × Fin 16 × Fin 16

def tausch : Perm Kanal := Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)

theorem gruppen (g a b : Fin 16) : tausch (g,a,b) = (g,b,a) := rfl
theorem zweimal : Function.Involutive tausch := fun _ => rfl
theorem kanaele : Fintype.card Kanal = 4096 := by norm_num [Kanal]

abbrev V (J : Type) := J → ℤ
variable {J : Type} [Fintype J]

def R (e : Perm J) (x : V J) : V J := fun j => x (e j)
def dot (w v : V J) := ∑ j, w j * v j

theorem gemeinsam (e : Perm J) (w v : V J) :
    dot (R e w) (R e v) = dot w v :=
  Equiv.sum_comp e fun j => w j * v j

theorem adjungiert (e : Perm J) (h : Function.Involutive e) (w v : V J) :
    dot (R e w) v = dot w (R e v) := by
  have hh : R e (R e v) = v := funext fun j => congrArg v (h j)
  simpa only [hh] using gemeinsam e w (R e v)

private theorem addL (a b c : V J) : dot (a+b) c = dot a c + dot b c := by
  simp [dot, add_mul, Finset.sum_add_distrib]

private theorem subL (a b c : V J) : dot (a-b) c = dot a c - dot b c := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

private theorem addR (a b c : V J) : dot a (b+c) = dot a b + dot a c := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private theorem subR (a b c : V J) : dot a (b-c) = dot a b - dot a c := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

/-- Summen und Differenzen sparen die Division durch zwei.
Bei beidseitiger Anwendung ergibt das den vierfachen Maßstab. -/
theorem zerlegung (e : Perm J) (h : Function.Involutive e) (w v : V J) :
    dot (w + R e w) (v + R e v) = 2 * dot w (v + R e v) ∧
    dot (w - R e w) (v - R e v) = 2 * dot w (v - R e v) ∧
    dot (w + R e w) (v - R e v) = 0 ∧
    dot (w - R e w) (v + R e v) = 0 ∧
    dot (w + R e w) (v + R e v) + dot (w - R e w) (v - R e v) = 4 * dot w v := by
  simp only [addL, subL, addR, subR, gemeinsam, adjungiert e h w v]
  omega

/-- Symmetrische Gewichte sind genau die linearen Leser, die für alle
möglichen Eingaben eine Umkehr nicht unterscheiden können. -/
theorem symmetrisch (e : Perm J) (h : Function.Involutive e) (w : V J) :
    (∀ v, dot w (R e v) = dot w v) ↔ R e w = w := by
  constructor
  · intro alle
    classical
    funext j
    let x : V J := fun k => if k = j then 1 else 0
    simpa [dot, x] using (adjungiert e h w x).trans (alle x)
  · intro hw v
    rw [← adjungiert e h, hw]

/-- Der Tausch der Ablesung und der Tausch der Gewichte sind äquivalent.
Der symmetrische Anteil ist blind für den Tausch, der gegenläufige
Anteil kehrt sein Vorzeichen um. -/
theorem anteile (e : Perm J) (h : Function.Involutive e) (w v : V J) :
    dot w (v + R e v) = dot (w + R e w) v ∧
    dot w (v - R e v) = dot (w - R e w) v ∧
    dot w (R e v + R e (R e v)) = dot w (v + R e v) ∧
    dot w (R e v - R e (R e v)) = -dot w (v - R e v) := by
  have hh : R e (R e v) = v := funext fun j => congrArg v (h j)
  rw [hh]
  simp only [addL, subL, addR, subR, adjungiert e h w v, true_and]
  constructor <;> ring

/-- Horizontal und vertikal sowie nah und fern sind jeweils eine
Auswahl und ihr Komplement. Beide ergänzen sich exakt. -/
def auswahl (f : J → Bool) (x : V J) : V J := fun j => if f j then x j else 0

theorem komplement (f : J → Bool) (w v : V J) :
    dot w (auswahl f v) = dot (auswahl f w) v ∧
    dot w (auswahl f v) + dot w (auswahl (fun j => !(f j)) v) = dot w v := by
  constructor
  · apply Finset.sum_congr rfl
    intro j _
    cases hj : f j <;> simp [auswahl, hj]
  · rw [← addR]
    congr 1
    funext j
    cases hj : f j <;> simp [auswahl, hj]

variable {T : Type} [Fintype T]

/-- T umfasst alle Beobachtungen, auch Wiederholungen und z = 0. -/
def gewicht (x : T → V J) (z : T → ℤ) : V J := fun j =>
  (Fintype.card T : ℤ) * (∑ t, x t j * z t) - (∑ t, x t j) * (∑ t, z t)

def zentriert (x : T → V J) (q : V J) : V J := fun j =>
  (Fintype.card T : ℤ) * q j - ∑ t, x t j

def strom (x : T → V J) (z : T → ℤ) (q : V J) :=
  dot (gewicht x z) (zentriert x q)

/-- Auch die Historie zur Zentrierung wird hier umgeordnet. -/
theorem beidseitig (e : Perm J) (x : T → V J) (z : T → ℤ) (q : V J) :
    strom (fun t => R e (x t)) z (R e q) = strom x z q :=
  gemeinsam e (gewicht x z) (zentriert x q)

/-- Dieselbe Mischung vor dem Lernen und am Testbild ist äquivalent
zur Mischung von Gewichten und zentrierten Werten nach dem Lernen.
Die Koeffizienten (1,1) und (1,−1) liefern die beiden Anteile. -/
def mischen (e : Perm J) (a b : ℤ) (x : V J) : V J :=
  fun j => a * x j + b * x (e j)

omit [Fintype J] in
theorem vor_zentrierung (e : Perm J) (a b : ℤ) (x : T → V J) (z : T → ℤ) (q : V J) :
    gewicht (fun t => mischen e a b (x t)) z = mischen e a b (gewicht x z) ∧
    zentriert (fun t => mischen e a b (x t)) (mischen e a b q) =
      mischen e a b (zentriert x q) := by
  constructor <;> funext j <;>
    simp only [gewicht, zentriert, mischen, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum] <;> ring

/-- Bei Umkehr nur des Testbilds bleibt das historische Mittel fest.
Symmetrische Gewichte reichen auch hier für gleichen Strom aus. -/
theorem nur_test (e : Perm J) (h : Function.Involutive e)
    (x : T → V J) (z : T → ℤ) (q : V J) (hw : R e (gewicht x z) = gewicht x z) :
    strom x z (R e q) = strom x z q := by
  have aufteilen (y : V J) :
      strom x z y = (Fintype.card T : ℤ) * dot (gewicht x z) y -
        dot (gewicht x z) (fun j => ∑ t, x t j) := by
    simp only [strom, dot, zentriert, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [aufteilen, aufteilen, (symmetrisch e h _).mpr hw]

end Research.PairReversal
