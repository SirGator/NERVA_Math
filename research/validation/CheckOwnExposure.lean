import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith

/-! H129. Passiver Vergleich einer Vorführung mit dem Archiv eigener
Tasten und ihrer sichtbaren Folgen. Jede Anfrage hat ein eigenes Archiv.
Nur frühere eigene Handlungen mit zugehörigem Folgebild dürfen darin
stehen. Diese zeitliche Auswahl ist an den Aufzeichnungen zu prüfen.

Die Ergebnisse gelten für den beschriebenen externen Beobachter. Sie
geben keine allgemeine Leistungsgrenze für NERVA an. -/
namespace Research.OwnExposure
noncomputable section
open scoped Classical

abbrev Kanal := Bool × Fin 64 × Fin 64

theorem beide_ebenen : Fintype.card Kanal = 8192 := by simp [Kanal]

variable {C I K : Type} [Fintype C]

/-- Alle Kanäle gemeinsam, wahlweise Raten oder Impulszahlen. -/
def abstand (x y : C → ℝ) := ∑ c, |x c - y c|

theorem dreieck (x y z : C → ℝ) :
    abstand x z ≤ abstand x y + abstand y z := by
  unfold abstand
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => abs_sub_le _ _ _

variable (bild : I → C → ℝ) (taste : I → K) (archiv : Finset I)

def naechster (x : C → ℝ) (i : I) :=
  i ∈ archiv ∧ ∀ j ∈ archiv, abstand x (bild i) ≤ abstand x (bild j)

/-- Kein Fund oder verschiedene Tasten am Minimum führen zur Enthaltung.
Mehrere gleich gute Beispiele derselben Taste sind erlaubt. -/
def meldet (x : C → ℝ) (k : K) :=
  (∃ i, naechster bild archiv x i) ∧ ∀ i, naechster bild archiv x i → taste i = k

theorem eindeutig {x : C → ℝ} {a b : K}
    (ha : meldet bild taste archiv x a) (hb : meldet bild taste archiv x b) : a = b := by
  obtain ⟨i,hi⟩ := ha.1
  exact (ha.2 i hi).symm.trans (hb.2 i hi)

theorem abdeckung {x : C → ℝ} {k : K} (h : meldet bild taste archiv x k) :
    ∃ i ∈ archiv, taste i = k := by
  obtain ⟨i,hi⟩ := h.1
  exact ⟨i,hi.1,h.2 i hi⟩

/-- Obergrenze auf die Trefferzahl, auch bei überlappenden Archiven.
Es wird über Anfragen gezählt, einschließlich Enthaltungen. -/
theorem trefferzahl {Q : Type} (anfragen : Finset Q) (frueher : Q → Finset I)
    (signal : Q → C → ℝ) (ziel : Q → K) :
    (anfragen.filter (fun q => meldet bild taste (frueher q) (signal q) (ziel q))).card ≤
    (anfragen.filter (fun q => ∃ i ∈ frueher q, taste i = ziel q)).card := by
  apply Finset.card_le_card
  intro q hq
  obtain ⟨mem,hit⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨mem,abdeckung bild taste _ hit⟩

theorem bindung {x : C → ℝ} {i j : I} (hi : naechster bild archiv x i)
    (hj : naechster bild archiv x j) (verschieden : taste i ≠ taste j) :
    ∀ k, ¬ meldet bild taste archiv x k := by
  intro k h
  exact verschieden ((h.2 i hi).trans (h.2 j hj).symm)

theorem konflikt {i j : I} (hi : i ∈ archiv) (hj : j ∈ archiv)
    (gleich : bild i = bild j) (verschieden : taste i ≠ taste j) :
    ∀ k, ¬ meldet bild taste archiv (bild i) k := by
  have null (l : I) (h : l ∈ archiv) (eq : bild i = bild l) :
      naechster bild archiv (bild i) l := by
    refine ⟨h,fun a _ => ?_⟩
    rw [← eq]
    simp only [abstand,sub_self,abs_zero,Finset.sum_const_zero]
    exact Finset.sum_nonneg fun c _ => abs_nonneg _
  exact bindung bild taste archiv (null i hi rfl) (null j hj gleich) verschieden

/-- Eine Störung der Anfrage um höchstens ε kann einen Vorsprung von
mehr als 2ε gegenüber allen fremden Tasten nicht aufzehren. -/
theorem stabil {x y : C → ℝ} {ε : ℝ} {i : I} (hi : i ∈ archiv)
    (stoerung : abstand x y ≤ ε)
    (vorsprung : ∀ j ∈ archiv, taste j ≠ taste i →
      abstand x (bild i) + 2*ε < abstand x (bild j)) :
    meldet bild taste archiv y (taste i) := by
  obtain ⟨l,hl,minimal⟩ :=
    Finset.exists_min_image archiv (fun j => abstand y (bild j)) ⟨i,hi⟩
  refine ⟨⟨l,hl,minimal⟩,?_⟩
  intro j hj
  by_contra falsch
  have symm : abstand y x = abstand x y :=
    Finset.sum_congr rfl fun c _ => abs_sub_comm _ _
  linarith [hj.2 i hi, dreieck y x (bild i), dreieck x y (bild j),
    vorsprung j hj.1 falsch]

/-- Schärfe des strikten Abstands. Bei ε gleich eins und exakt zwei
Einheiten Vorsprung liegt die gestörte Anfrage in der Mitte. -/
theorem grenzfall :
    let beispiel := fun (k : Bool) (_ : Unit) => if k then (2 : ℝ) else 0
    let mitte := fun _ : Unit => (1 : ℝ)
    abstand (beispiel false) mitte = 1 ∧
    abstand (beispiel false) (beispiel false) + 2*1 = abstand (beispiel false) (beispiel true) ∧
    ∀ k, ¬ meldet beispiel id Finset.univ mitte k := by
  intro beispiel mitte
  have beide (k : Bool) : naechster beispiel Finset.univ mitte k := by
    refine ⟨Finset.mem_univ _,fun j _ => ?_⟩
    cases k <;> cases j <;> norm_num [abstand,beispiel,mitte]
  refine ⟨?_,?_,bindung beispiel id Finset.univ (beide false) (beide true) (by decide)⟩
  all_goals norm_num [abstand,beispiel,mitte]

section Tausch

variable {Reiz : Type}

/-- Vereinfachte Welt mit fester, sogar injektiver Wirkung je Taste.
Die Kopie der eigenen Handlung ist zugänglich. Bei einer Vorführung
sind nur die Folgen der verborgenen Laborhandlungen zugänglich. -/
def sichtbar (wirkung : K → Reiz) (eigene vorgefuehrt : List K) :=
  (eigene.map (fun k => (k,wirkung k)), vorgefuehrt.map wirkung)

/-- Zwei unbenutzte eigene Tasten können ihre Wirkungen tauschen.
Das Labor tauscht die verborgenen Handlungen entsprechend. Die erste
sichtbare Vorführung müsste einmal durch a, einmal durch b nachgeahmt
werden. Beide Welten bleiben selbst bei beliebig vielen weiteren
Vorführungen ununterscheidbar. Vorausgesetzt ist, dass keine zusätzliche
Information die Zuordnung festlegt. -/
theorem tausch [DecidableEq K] (wirkung : K → Reiz) (inj : Function.Injective wirkung)
    (eigene : List K) (a b : K) (verschieden : a ≠ b)
    (neuA : a ∉ eigene) (neuB : b ∉ eigene) (weitere : List K) :
    let π := Equiv.swap a b
    let andere := wirkung ∘ π
    let links := sichtbar wirkung eigene (a :: weitere)
    let rechts := sichtbar andere eigene (b :: weitere.map π)
    Function.Injective andere ∧ andere a ≠ wirkung a ∧ andere b = wirkung a ∧
    links = rechts ∧
    ∀ lese : (List (K × Reiz) × List Reiz) → Option K,
      ¬ (lese links = some a ∧ lese rechts = some b) := by
  intro π andere links rechts
  have fest (k : K) (h : k ∈ eigene) : π k = k := by
    apply Equiv.swap_apply_of_ne_of_ne
    · exact fun eq => neuA (eq ▸ h)
    · exact fun eq => neuB (eq ▸ h)
  have gleich : links = rechts := by
    have eig : eigene.map (fun k => (k,wirkung k)) = eigene.map (fun k => (k,andere k)) := by
      apply List.map_congr_left
      intro k hk
      simp only [andere,Function.comp_apply,fest k hk]
    unfold links rechts sichtbar
    rw [eig]
    simp [andere,π,Function.comp_def]
  refine ⟨inj.comp π.injective,?_,?_,gleich,?_⟩
  · simpa [andere,π] using inj.ne verschieden.symm
  · simp [andere,π]
  · intro lese h
    exact verschieden (Option.some.inj (h.1.symm.trans ((congrArg lese gleich).trans h.2)))

end Tausch
end
end Research.OwnExposure
