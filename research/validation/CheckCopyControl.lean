import Mathlib

/-!
H174. Die beiden Kopieraufträge stehen an erster und dritter Stelle.
Die Klasse aller Platzierungen mit derselben Kopierzahl ist unter dem
gleichzeitigen Tausch der beiden Gegenpaare abgeschlossen. Das genügt
für die Bestimmung des Mittelwerts. Es gibt keine Annahme über die
Unabhängigkeit von Messungen oder die Verteilung neuronaler Antworten.
-/
namespace Research.CopyControl
open Finset

abbrev Gruppe := Bool × Bool × Bool × Bool

def tausch : Gruppe → Gruppe
  | (a,b,c,d) => (b,a,d,c)

def kopien : Gruppe → ℕ
  | (a,b,c,d) => a.toNat + b.toNat + c.toNat + d.toNat

def treffer : Gruppe → ℕ
  | (a,b,c,d) => a.toNat + (!b).toNat + c.toNat + (!d).toNat

theorem paar (x : Gruppe) : tausch (tausch x) = x ∧
    kopien (tausch x) = kopien x ∧ treffer (tausch x) + treffer x = 4 := by
  rcases x with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Zwei Treffer pro Vierergruppe bei gleich gewichteten Platzierungen. -/
theorem mittel (S : Finset Gruppe) (h : ∀ x ∈ S, tausch x ∈ S) :
    ∑ x ∈ S, treffer x = 2 * S.card := by
  have inv : ∑ x ∈ S, treffer (tausch x) = ∑ x ∈ S, treffer x := by
    apply sum_bij' (fun x _ => tausch x) (fun x _ => tausch x)
    · exact h
    · exact h
    · exact fun x _ => (paar x).1
    · exact fun x _ => (paar x).1
    · exact fun _ _ => rfl
  have g : (∑ x ∈ S, treffer (tausch x)) + ∑ x ∈ S, treffer x = S.card * 4 := by
    rw [← sum_add_distrib]
    simp only [fun x => (paar x).2.2, sum_const, smul_eq_mul]
  rw [inv] at g
  omega

theorem verteilung (k : ℕ) :
    let S := univ.filter (fun x => kopien x = k)
    ∑ x ∈ S, treffer x = 2 * S.card := by
  apply mittel
  intro x hx
  simpa only [mem_filter, (paar x).2.1, mem_univ, true_and] using
    (show kopien x = k from (mem_filter.mp hx).2)

end Research.CopyControl
