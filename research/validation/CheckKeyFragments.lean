import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Fin

/-! H131. Nachträgliche Referenz für einen abgeschlossenen Versuch.
Die Folge enthält die tatsächlich gesendeten physischen Tasten in ihrer
Reihenfolge. Pausen entfallen. Rücktaste und Enter bleiben eigene Tasten.
Eine Teilfolge allein belegt weder Absenden noch passende Gastwirkung. -/
namespace Research.KeyFragments
open Equiv

variable {K : Type} {n m : ℕ}

def fenster (s : Fin (n+1-m)) : Fin m ↪ Fin n where
  toFun i := ⟨s.val+i.val,by omega⟩
  inj' := fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def fund (x : Fin n → K) (w : Fin m ↪ K) (s : Fin (n+1-m)) :=
  ∀ i, x (fenster s i) = w i

/-- Enthält das Muster jede Taste höchstens einmal, können seine
Vorkommen an verschiedenen Startstellen keine Position teilen. -/
theorem getrennt {x : Fin n → K} {w : Fin m ↪ K} {s t : Fin (n+1-m)}
    (hs : fund x w s) (ht : fund x w t) (vor : s < t) : s.val + m ≤ t.val := by
  by_contra kurz
  let i : Fin m := ⟨t.val - s.val,by omega⟩
  let j : Fin m := ⟨0,by omega⟩
  have pos : fenster s i = fenster t j := by
    apply Fin.ext
    change s.val + (t.val - s.val) = t.val + 0
    omega
  have eq := w.injective ((hs i).symm.trans ((congrArg x pos).trans (ht j)))
  have h := congrArg Fin.val eq
  simp only [i,j] at h
  omega

def ls : Fin 2 ↪ Char := ⟨fun i => if i = 0 then 'l' else 's',by
  unfold Function.Injective
  decide⟩
def pwd : Fin 3 ↪ Char := ⟨fun i => if i = 0 then 'p' else if i = 1 then 'w' else 'd',by
  unfold Function.Injective
  decide⟩

theorem verschiedene_fragmente {x : Fin n → Char} {s : Fin (n+1-2)} {t : Fin (n+1-3)}
    (hs : fund x ls s) (ht : fund x pwd t) (i : Fin 2) (j : Fin 3) :
    fenster s i ≠ fenster t j := by
  have disj : ∀ a b, ls a ≠ pwd b := by decide
  intro eq
  exact disj i j ((hs i).symm.trans ((congrArg x eq).trans (ht j)))

/-- Jede geordnete Auswahl von m unterschiedlichen Positionen
kommt unter den n! Vertauschungen mit gleicher Häufigkeit vor. -/
private theorem gleichverteilt (s : Fin m ↪ Fin n) (wert : (Fin m ↪ Fin n) → ℕ) :
    (∑ e : Perm (Fin n), wert (s.trans e.toEmbedding)) * n.descFactorial m =
    n.factorial * ∑ t, wert t := by
  have gleich (t : Fin m ↪ Fin n) :
      (∑ e : Perm (Fin n), wert (s.trans e.toEmbedding)) =
      ∑ e : Perm (Fin n), wert (t.trans e.toEmbedding) := by
    obtain ⟨a,h⟩ := Perm.exists_extending_pair s t s.injective t.injective
    have eq : s.trans a.toEmbedding = t := Function.Embedding.ext h
    subst t
    exact (Equiv.sum_comp (Equiv.mulRight a)
      (fun e => wert (s.trans e.toEmbedding))).symm
  calc
    _ = ∑ _t : Fin m ↪ Fin n, ∑ e : Perm (Fin n), wert (s.trans e.toEmbedding) := by
      simp [mul_comm]
    _ = ∑ t : Fin m ↪ Fin n, ∑ e : Perm (Fin n), wert (t.trans e.toEmbedding) :=
      Finset.sum_congr rfl fun t _ => gleich t
    _ = ∑ e : Perm (Fin n), ∑ t : Fin m ↪ Fin n, wert (t.trans e.toEmbedding) := Finset.sum_comm
    _ = ∑ _e : Perm (Fin n), ∑ t, wert t :=
      Finset.sum_congr rfl fun e _ => Equiv.sum_comp (Equiv.embeddingCongr (Equiv.refl _) e) wert
    _ = _ := by simp [Fintype.card_perm]

variable (x : Fin n → K) (w : Fin m ↪ K)

/-- Wegen der verschiedenen Mustertasten sind die Positionen, die für
die einzelnen Zeichen gewählt werden, automatisch verschieden. -/
private def passende :
    {t : Fin m ↪ Fin n // ∀ i, x (t i) = w i} ≃ ((i : Fin m) → {j // x j = w i}) where
  toFun t i := ⟨t.val i,t.property i⟩
  invFun u := ⟨⟨fun i => (u i).val,by
    intro a b h
    exact w.injective ((u a).property.symm.trans ((congrArg x h).trans (u b).property))⟩,
    fun i => (u i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [DecidableEq K]

def vorrat (k : K) := (Finset.univ.filter fun i => x i = k).card
def wert (t : Fin m ↪ Fin n) := if ∀ i, x (t i) = w i then 1 else 0
def anzahl := ∑ s : Fin (n+1-m), wert x w (fenster s)

private theorem produkt : (∑ t, wert x w t) = ∏ i, vorrat x (w i) := by
  have h := Fintype.card_congr (passende x w)
  rw [Fintype.card_pi] at h
  simpa only [Fintype.card_subtype, Finset.card_filter, vorrat, wert] using h

/-- Exakter Erwartungswert durch Kreuzmultiplikation für m ≤ n.
Gezählt werden alle Vorkommen, keine Wahrscheinlichkeit für mindestens
eines. Die möglichen Startstellen müssen nicht unabhängig sein. -/
theorem erwartung :
    (∑ e : Perm (Fin n), anzahl (x ∘ e) w) * n.descFactorial m =
    n.factorial * (n+1-m) * ∏ i, vorrat x (w i) := by
  unfold anzahl
  rw [Finset.sum_comm,Finset.sum_mul]
  calc
    _ = ∑ _s : Fin (n+1-m), n.factorial * ∏ i, vorrat x (w i) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← produkt]
      exact gleichverteilt (fenster s) (wert x w)
    _ = _ := by simp; ac_rfl

theorem zu_kurz (h : n < m) : anzahl x w = 0 := by
  unfold anzahl
  have empty : IsEmpty (Fin (n+1-m)) := ⟨fun i => by
    have bound := i.isLt
    omega⟩
  exact Fintype.sum_empty _

/-- Für ls ist der Erwartungswert die Anzahl L mal Anzahl S geteilt durch n. -/
theorem ls_erwartung (t : Fin n → Char) (h : 2 ≤ n) :
    (∑ e : Perm (Fin n), anzahl (t ∘ e) ls) * n =
    n.factorial * (vorrat t 'l' * vorrat t 's') := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n-1)
  have eq := erwartung t ls
  rw [Nat.descFactorial_succ,Nat.descFactorial_one,Fin.prod_univ_two,
    show n+1-2 = n-1 by omega] at eq
  rw [mul_left_comm,eq,mul_comm n.factorial,mul_assoc]
  rfl

/-- Für pwd wird das Produkt der drei Anzahlen durch n mal (n−1) geteilt. -/
theorem pwd_erwartung (t : Fin n → Char) (h : 3 ≤ n) :
    (∑ e : Perm (Fin n), anzahl (t ∘ e) pwd) * ((n-1)*n) =
    n.factorial * (vorrat t 'p' * vorrat t 'w' * vorrat t 'd') := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n-2)
  have eq := erwartung t pwd
  rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_one,
    Fin.prod_univ_three,show n+1-3 = n-2 by omega] at eq
  rw [mul_left_comm,eq,mul_comm n.factorial,mul_assoc]
  rfl

end Research.KeyFragments
