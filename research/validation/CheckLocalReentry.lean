import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Iterate

/-! H134. Eine lokale Regel für jeden Kontakt zwischen Reizkanal und
Rückmeldezelle. Ein positiver Zähler bedeutet eine leitende Verbindung.
Der ganzzahlige Antrieb ist in Sechzehnteln angegeben. Ob eine Zelle
tatsächlich feuert oder eine Taste ausgegeben wird, ist hier offen. -/
namespace Research.LocalReentry
open Finset
open scoped symmDiff

abbrev Gewicht := Fin 5

def schritt (kopie aktiv : Bool) (w : Gewicht) : Gewicht :=
  if kopie then
    if aktiv then ⟨min 4 (w.val+1),by omega⟩ else ⟨w.val-1,by omega⟩
  else w

theorem ohne_kopie (aktiv : Bool) (w : Gewicht) : schritt false aktiv w = w := rfl

theorem folge (aktiv : Bool) (w : Gewicht) (n : ℕ) :
    ((schritt true aktiv)^[n] w).val =
    if aktiv then min 4 (w.val+n) else w.val-n := by
  induction n with
  | zero =>
    cases aktiv <;> simp
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases aktiv <;> simp [schritt] at ih ⊢ <;> omega

/-- Vier übereinstimmende Rückmeldungen überschreiben jede Vorgeschichte.
Bei voller Stärke übersteht ein Kontakt noch drei Gegenbeispiele. -/
theorem vier (w : Gewicht) :
    (schritt true true)^[4] w = 4 ∧ (schritt true false)^[4] w = 0 ∧
    (schritt true false)^[3] 4 = 1 := by
  refine ⟨Fin.ext ?_,Fin.ext ?_,rfl⟩
  · rw [folge]
    change min 4 (w.val+4) = 4
    omega
  · rw [folge]
    change w.val-4 = 0
    omega

variable {I K : Type} [DecidableEq I]

def lernen (X : Finset I) (kopie : K → Bool) (w : K → I → Gewicht) :=
  fun k i => schritt (kopie k) (decide (i ∈ X)) (w k i)

theorem lokal (X : Finset I) (kopie : K → Bool) (w : K → I → Gewicht)
    (k : K) (still : kopie k = false) : lernen X kopie w k = w k := by
  funext i
  simp [lernen,still,ohne_kopie]

def kontakte [Fintype I] (w : I → Gewicht) := univ.filter fun i => 0 < (w i).val

/-- Bei gleicher Rückmeldung werden die aktiven Kanäle schon beim
ersten Kontakt leitend. Frühere fremde Spuren können länger bleiben. -/
theorem aufbau [Fintype I] (X : Finset I) (w : I → Gewicht) (n : ℕ) (hn : 0 < n) :
    kontakte (fun i => (schritt true (decide (i ∈ X)))^[n] (w i)) =
    X ∪ (univ.filter fun i => n < (w i).val) := by
  ext i
  simp only [kontakte,mem_filter,mem_univ,true_and,mem_union,folge]
  by_cases h : i ∈ X <;> simp [h] <;> omega

theorem stabil [Fintype I] (X : Finset I) (w : I → Gewicht) :
    kontakte (fun i => (schritt true (decide (i ∈ X)))^[4] (w i)) = X ∧
    (kontakte w = X → kontakte (fun i => schritt true (decide (i ∈ X)) (w i)) = X) := by
  constructor
  · rw [aufbau X w 4 (by decide)]
    ext i
    simp [show ¬ 4 < (w i).val by omega]
  · intro alt
    change kontakte (fun i => (schritt true (decide (i ∈ X)))^[1] (w i)) = X
    rw [aufbau X w 1 (by decide), ← alt]
    apply union_eq_left.mpr
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, lt_trans (by decide : 0 < 1) (mem_filter.mp hi).2⟩

def antrieb (C X : Finset I) : ℤ :=
  32 * ((C ∩ X).card : ℤ) - 16 * (C.card : ℤ) - 15 * (X.card : ℤ)

def reicht (C X : Finset I) := 8 ≤ antrieb C X

theorem identitaet (C X : Finset I) :
    antrieb C X = (X.card : ℤ) - 16 * ((C ∆ X).card : ℤ) := by
  have disj : Disjoint (C \ X) (X \ C) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  have a := card_inter_add_card_sdiff C X
  have b := card_inter_add_card_sdiff X C
  rw [inter_comm X C] at b
  rw [antrieb, Finset.symmDiff_def, card_union_of_disjoint disj]
  omega

theorem schwelle (C X : Finset I) :
    reicht C X ↔ 8 + 16 * (C ∆ X).card ≤ X.card := by
  rw [reicht, identitaet]
  omega

theorem ungepraegt (X : Finset I) : ¬reicht ∅ X := by
  simp [reicht,antrieb]
  omega

theorem klein (C X : Finset I) (wenige : X.card < 24) :
    reicht C X ↔ 8 ≤ X.card ∧ C = X := by
  rw [schwelle, ← Finset.symmDiff_eq_empty, ← card_eq_zero]
  omega

private theorem groesse (C X : Finset I) : C.card ≤ X.card + (C ∆ X).card := by
  apply le_trans _ (card_union_le X (C ∆ X))
  apply card_le_card
  intro i hi
  by_cases h : i ∈ X
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_symmDiff.mpr (Or.inl ⟨hi,h⟩))

private theorem dreieck (C D X : Finset I) :
    (C ∆ D).card ≤ (C ∆ X).card + (D ∆ X).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  simp only [mem_union,mem_symmDiff] at hi ⊢
  grind

/-- Scharfe Grenze für alle Störungen von höchstens e Kanälen. Beim
Entfernen eines aktiven Kanals fallen 16 Einheiten für die Abweichung
an und eine weitere Einheit geht durch die kleinere Eingabe verloren. -/
theorem robust (C : Finset I) (e : ℕ) :
    (∀ X, (C ∆ X).card ≤ e → reicht C X) ↔ 8 + 17*e ≤ C.card := by
  constructor
  · intro alle
    obtain ⟨X,sub,g⟩ := exists_subset_card_eq (Nat.sub_le C.card e)
    have d : (C ∆ X).card = C.card - X.card := by
      rw [Finset.symmDiff_def, sdiff_eq_empty_iff_subset.mpr sub, union_empty,
        card_sdiff_of_subset sub]
    have h := (schwelle C X).mp (alle X (by omega))
    omega
  · intro gross X nah
    apply (schwelle C X).mpr
    have := groesse C X
    omega

/-- Bei ausreichendem Abstand können nicht beide Kontaktmuster
die Schwelle für dieselbe Eingabe erreichen. -/
theorem trennung (C D X : Finset I)
    (fern : 2 * ((X.card-8)/16) < (C ∆ D).card) (ja : reicht C X) : ¬reicht D X := by
  rw [schwelle] at ja ⊢
  have := dreieck C D X
  omega

/-- Eine hinreichende Trennung schon vor Kenntnis der gestörten Eingabe. -/
theorem robust_getrennt (C D X : Finset I) (e : ℕ)
    (gross : 8 + 17*e ≤ C.card) (nah : (C ∆ X).card ≤ e)
    (fern : C.card + 17*e < 8 + 16*(C ∆ D).card) : reicht C X ∧ ¬reicht D X := by
  refine ⟨(robust C e).mpr gross X nah,?_⟩
  have d := dreieck C D X
  have g := groesse X C
  rw [symmDiff_comm X C] at g
  rw [schwelle]
  omega

/-- Eine gemeinsame Umbenennung der Reizkanäle und Rückmeldezellen
ändert weder die lokale Regel noch den zugehörigen Antrieb. -/
theorem umbenennen {J L : Type} [DecidableEq J] (f : I ≃ J) (g : K ≃ L)
    (C X : Finset I) (kopie : K → Bool) (w : K → I → Gewicht) (k : K) (i : I) :
    lernen (X.image f) (kopie ∘ g.symm) (fun l j => w (g.symm l) (f.symm j)) (g k) (f i) =
      lernen X kopie w k i ∧ antrieb (C.image f) (X.image f) = antrieb C X := by
  constructor
  · simp [lernen]
  · rw [identitaet, identitaet, ← image_symmDiff C X f.injective,
      card_image_of_injective _ f.injective, card_image_of_injective _ f.injective]

end Research.LocalReentry
