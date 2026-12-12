import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int

/-! H132. Pro Paar sind Zustand, Eigenkopie, Zeit und Zufallszustand
fest. Nur das aktuelle oder das frühere Bild wird eingespielt. Alle
Paarwerte beziehen sich auf die motorischen Vorschläge einschließlich
Stille bei gesperrtem Gerät. Eine gemeinsame Umbenennung der 29 Ports
gilt für die gesamte Aufzeichnung. Sie ändert keine Eingabe im Gast. -/
namespace Research.MotorImitation
open Equiv

abbrev Port := Fin 29
abbrev Ziel := Fin 5
abbrev Namen := Ziel ↪ Port
abbrev Wahl := Option Port

structure Paar where
  ziel : Ziel
  aktuell : Wahl
  vorher : Wahl

def trifft (p : Port) (w : Wahl) : ℤ := if w = some p then 1 else 0
def aktiv (w : Wahl) : ℤ := if w = none then 0 else 1
def differenz (z : Namen) (p : Paar) :=
  trifft (z p.ziel) p.aktuell - trifft (z p.ziel) p.vorher
def wechsel (p : Paar) : ℤ := if p.aktuell = p.vorher then 0 else 1
def mehr (p : Paar) := aktiv p.aktuell - aktiv p.vorher

theorem pro_paar (z : Namen) (p : Paar) : |differenz z p| ≤ wechsel p := by
  by_cases h : p.aktuell = p.vorher
  · simp [wechsel,differenz,h]
  · simp only [wechsel, h, ↓reduceIte, differenz, trifft]
    split_ifs <;> decide

/- Jeder Index benennt ein eigenes Paar. Wiederholungen dürfen gleiche
Werte haben, ohne dass Beobachtungen als unabhängig gelten. -/
variable {I : Type} [Fintype I]

def delta (z : Namen) (daten : I → Paar) := ∑ i, differenz z (daten i)

theorem schranke (z : Namen) (daten : I → Paar) :
    |delta z daten| ≤ ∑ i, wechsel (daten i) := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  exact Finset.sum_le_sum fun i _ => pro_paar z (daten i)

/-- Die Zuordnung ordnet jedem Ziel den als Treffer gewerteten Port zu. -/
def umbenennen (e : Perm Port) : Perm Namen where
  toFun z := z.trans e.toEmbedding
  invFun z := z.trans e.symm.toEmbedding
  left_inv z := by ext j; simp
  right_inv z := by ext j; simp

theorem fuenf_ziele : Fintype.card Namen = 14250600 := by
  rw [Fintype.card_embedding_eq]
  simp only [Port,Ziel,Fintype.card_fin]
  decide

private theorem einmal (p : Port) (w : Wahl) :
    (∑ e : Perm Port, trifft (e p) w) * 29 =
    (Fintype.card (Perm Port) : ℤ) * aktiv w := by
  have gleich (q : Port) :
      (∑ e : Perm Port, trifft (e p) w) = ∑ e : Perm Port, trifft (e q) w := by
    have eq := Equiv.sum_comp (Equiv.mulRight (swap p q)) (fun e => trifft (e p) w)
    change (∑ e : Perm Port, trifft (e (swap p q p)) w) = _ at eq
    rw [swap_apply_left] at eq
    exact eq.symm
  have summe (e : Perm Port) : (∑ q, trifft (e q) w) = aktiv w := by
    rw [Equiv.sum_comp e (fun q => trifft q w)]
    cases w <;> simp [aktiv,trifft]
  calc
    _ = ∑ _q : Port, ∑ e : Perm Port, trifft (e p) w := by simp [Port,mul_comm]
    _ = ∑ q : Port, ∑ e : Perm Port, trifft (e q) w :=
      Finset.sum_congr rfl fun q _ => gleich q
    _ = ∑ e : Perm Port, ∑ q : Port, trifft (e q) w := Finset.sum_comm
    _ = _ := by simp [summe]

/-- Exakter Erwartungswert ohne Division. Im Mittel ist das Trefferdelta
gleich der Änderung der Anzahl aktiver Vorschläge geteilt durch 29.
Ein Wechsel zwischen zwei Tasten trägt im Mittel null bei. -/
theorem erwartung (z : Namen) (daten : I → Paar) :
    (∑ e : Perm Port, delta (umbenennen e z) daten) * 29 =
    (Fintype.card (Perm Port) : ℤ) * ∑ i, mehr (daten i) := by
  unfold delta
  rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let p := daten i
  change (∑ e : Perm Port, (trifft (e (z p.ziel)) p.aktuell -
      trifft (e (z p.ziel)) p.vorher)) * 29 = _ * (aktiv p.aktuell - aktiv p.vorher)
  rw [Finset.sum_sub_distrib,sub_mul,einmal,einmal,mul_sub]

/-- Exakte Verteilung für jede ganzzahlige Prüfgröße, insbesondere einen
Indikator für Werte ab einer festen Grenze. Über die fünf Zielbuchstaben
genügen alle geordneten Auswahlen ohne Zurücklegen. -/
theorem verteilung (z : Namen) (wert : Namen → ℤ) :
    (∑ e : Perm Port, wert (umbenennen e z)) * 14250600 =
    (Fintype.card (Perm Port) : ℤ) * ∑ w : Namen, wert w := by
  have gleich (w : Namen) :
      (∑ e : Perm Port, wert (umbenennen e z)) = ∑ e : Perm Port, wert (umbenennen e w) := by
    obtain ⟨a,h⟩ := Perm.exists_extending_pair z w z.injective w.injective
    have name : umbenennen a z = w := Function.Embedding.ext (fun j => h j)
    subst w
    exact (Equiv.sum_comp (Equiv.mulRight a) (fun e => wert (umbenennen e z))).symm
  calc
    _ = ∑ _w : Namen, ∑ e : Perm Port, wert (umbenennen e z) := by
      rw [Finset.sum_const,Finset.card_univ,fuenf_ziele,nsmul_eq_mul,mul_comm]
      rfl
    _ = ∑ w : Namen, ∑ e : Perm Port, wert (umbenennen e w) :=
      Finset.sum_congr rfl fun w _ => gleich w
    _ = ∑ e : Perm Port, ∑ w : Namen, wert (umbenennen e w) := Finset.sum_comm
    _ = ∑ _e : Perm Port, ∑ w : Namen, wert w :=
      Finset.sum_congr rfl fun e _ => Equiv.sum_comp (umbenennen e) wert
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- Rechenkontrolle für die Histogrammsumme. Jede Zielposition hat
genau 491400 mögliche Ergänzungen der übrigen vier Zielnamen. -/
theorem histogrammsumme (z : Namen) (daten : I → Paar) :
    (∑ w : Namen, delta w daten) = 491400 * ∑ i, mehr (daten i) := by
  let m := (Fintype.card (Perm Port) : ℤ)
  have nz : m ≠ 0 := by
    exact Int.ofNat_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ nz
  calc
    m * (∑ w : Namen, delta w daten) =
        (∑ e : Perm Port, delta (umbenennen e z) daten) * 14250600 :=
      (verteilung z (fun w => delta w daten)).symm
    _ = ((∑ e : Perm Port, delta (umbenennen e z) daten) * 29) * 491400 := by
      rw [mul_assoc]
      rfl
    _ = _ := by
      rw [erwartung]
      dsimp only [m]
      ac_rfl

/-- Eine bloße Reaktion auf ein neues Cursorbild kann ein positives Delta
erzeugen. An allen 40 Stellen wählt das Netz nach dem Bildwechsel denselben
Port und bleibt beim alten Bild stumm. Es erhält kein Ziellabel. -/
def reiz (port : Port) (i : Fin 8 × Ziel) : Paar := ⟨i.2,some port,none⟩

theorem ohne_nachahmung (z : Namen) :
    delta z (reiz (z 0)) = 8 ∧
    (∑ i, wechsel (reiz (z 0) i)) = 40 ∧
    (∑ i, mehr (reiz (z 0) i)) = 40 := by
  constructor
  · rw [delta,Fintype.sum_prod_type]
    simp [differenz,trifft,reiz,z.injective.eq_iff,Ziel]
  · simp [wechsel,mehr,aktiv,reiz,Ziel]

end Research.MotorImitation
