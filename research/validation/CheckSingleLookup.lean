import Mathlib

/-!
H243. Eine Frage, vier Ordner und ein gleichbleibendes Endzeichen.
Die Sätze gelten für eine deterministische Fortsetzung einschließlich
festgelegtem Zufallsstrom. Die Bildgleichheit und der tatsächliche
Informationszugang sind Voraussetzungen, die im Versuch zu prüfen sind.
-/
namespace Research.SingleLookup
open Finset

abbrev Ordner := Fin 4
abbrev Zeichen := Fin 5

def anfang (i : Ordner) : Zeichen := i.castSucc
def ende : Zeichen := Fin.last 4

theorem verschieden (i : Ordner) : anfang i ≠ ende := by
  unfold anfang ende
  exact Fin.castSucc_ne_last i

def trifft (z : Option Zeichen) (y : Zeichen) : ℕ := if z = some y then 1 else 0

/-- Ignorieren der Frage begrenzt die Summe richtiger Anfangs- und
Endbuchstaben, selbst wenn der Ordner schon perfekt erkannt wurde. -/
theorem gleiche_antwort (z : Ordner → Option Zeichen) :
    ∑ i, (trifft (z i) (anfang i) + trifft (z i) ende) ≤ 4 := by
  calc
    _ ≤ ∑ _i : Ordner, 1 := by
      apply Finset.sum_le_sum
      intro i _
      have h := verschieden i
      unfold trifft
      split_ifs with a b <;> simp_all
    _ = 4 := by simp [Ordner]

/-- Wenn beide Antworten stimmen, muss sich die Antwort auf das
geänderte Ziel beziehen können. Die Ursache des Wechsels bleibt offen. -/
theorem wechsel (i : Ordner) (a b : Option Zeichen)
    (ha : a = some (anfang i)) (hb : b = some ende) : a ≠ b := by
  simp [ha, hb, verschieden i]

/-- Viermal korrektes Endzeichen lässt sich ohne Information
über den Ordner erreichen. -/
theorem konstant : ∃ z : Option Zeichen, ∀ i : Ordner,
    trifft z ende = 1 ∧ trifft z (anfang i) = 0 := by
  refine ⟨some ende, fun i => ?_⟩
  simp [trifft, (verschieden i).symm]

section Verlauf
variable {S : Type} (start : S) (schritt : Ordner → S → S)

/-- Der Zustand kann die vollständige Motor- und Bildgeschichte enthalten. -/
def lauf (i : Ordner) (t : ℕ) := (schritt i)^[t] start

/-- Solange eigene Handlungen keinen Namen offenlegen und die Bilder
gleich bleiben, können beliebig viele weitere Schritte blind bleiben. -/
theorem blind (i j : Ordner) (n : ℕ)
    (gleich : ∀ t < n, schritt i (lauf start schritt i t) = schritt j (lauf start schritt i t)) :
    lauf start schritt i n = lauf start schritt j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun t ht => gleich t (by omega))
    have step (x : Ordner) :
        lauf start schritt x (n+1) = schritt x (lauf start schritt x n) :=
      Function.iterate_succ_apply' _ _ _
    rw [step, step, gleich n (by omega), e]

/-- Bei gleicher Beobachtungswirkung aller bisher erreichten Handlungen
kann maximal einer der vier verschiedenen Anfangsbuchstaben stimmen. -/
theorem hoechstens_einer (n : ℕ) (antwort : S → Option Zeichen)
    (gleich : ∀ i j t, t < n →
      schritt i (lauf start schritt i t) = schritt j (lauf start schritt i t)) :
    (univ.filter fun i => antwort (lauf start schritt i n) = some (anfang i)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have h := (mem_filter.mp hi).2
  rw [blind start schritt i j n (gleich i j), (mem_filter.mp hj).2] at h
  exact (Fin.castSucc_injective _ (Option.some.inj h)).symm

/-- Unterschiedliche korrekte Antworten erfordern einen Unterschied
der Wirkung auf einem erreichten Zustand, keine bestimmte Tastenfolge. -/
theorem information (i j : Ordner) (h : i ≠ j) (n : ℕ) (antwort : S → Option Zeichen)
    (a : antwort (lauf start schritt i n) = some (anfang i))
    (b : antwort (lauf start schritt j n) = some (anfang j)) :
    ∃ t < n, schritt i (lauf start schritt i t) ≠ schritt j (lauf start schritt i t) := by
  by_contra! eq
  rw [blind start schritt i j n eq, b] at a
  exact h (Fin.castSucc_injective _ (Option.some.inj a)).symm
end Verlauf
end Research.SingleLookup
