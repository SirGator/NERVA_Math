import Mathlib

/-!
H164. Eine Zelle, eine ganzzahlige Schwelle θ für alle Ansichten.
p soll langsam abklingen und q schnell. Gleichheit mit θ zählt zur
langsamen Rate. Der Test betrifft die vorgegebene Ratenzuordnung,
nicht die spätere Motorwahl oder die Leistung auf weiteren Bildern.
-/
namespace Research.ContextThreshold
open Finset

def passt (p q θ : ℤ) := q < θ ∧ θ ≤ p

variable {I : Type} [Fintype I]

section Intervall
variable [Nonempty I]

def minP (p : I → ℤ) := (univ.image p).min' (univ_nonempty.image p)
def maxQ (q : I → ℤ) := (univ.image q).max' (univ_nonempty.image q)

/-- Auch die offenen und geschlossenen Endpunkte sind festgelegt. -/
theorem intervall (p q : I → ℤ) (θ : ℤ) :
    (∀ i, passt (p i) (q i) θ) ↔ maxQ q < θ ∧ θ ≤ minP p := by
  constructor
  · intro alle
    obtain ⟨i, _, hi⟩ := mem_image.mp (max'_mem (univ.image q) (univ_nonempty.image q))
    obtain ⟨j, _, hj⟩ := mem_image.mp (min'_mem (univ.image p) (univ_nonempty.image p))
    unfold maxQ minP
    rw [← hi, ← hj]
    exact ⟨(alle i).1, (alle j).2⟩
  · rintro ⟨lo, hi⟩ i
    exact ⟨lt_of_le_of_lt (le_max' _ _ (mem_image_of_mem q (mem_univ i))) lo,
      le_trans hi (min'_le _ _ (mem_image_of_mem p (mem_univ i)))⟩

theorem existenz (p q : I → ℤ) :
    (∃ θ, ∀ i, passt (p i) (q i) θ) ↔ maxQ q < minP p := by
  simp only [intervall]
  exact ⟨fun ⟨_, h, g⟩ => h.trans_le g, fun h => ⟨minP p, h, le_rfl⟩⟩

end Intervall

/-- Pro Paar gibt es zwei einzelne Anforderungen. -/
def fehler (p q θ : ℤ) : ℕ := (if p < θ then 1 else 0) + (if θ ≤ q then 1 else 0)

theorem einzeln (p q θ : ℤ) (blockiert : p ≤ q) : 1 ≤ fehler p q θ := by
  unfold fehler
  split_ifs <;> omega

/-- In richtiger Reihenfolge scheitert höchstens eine Anforderung.
Dann zählt die Summe der Einzelfehler genau die fehlerhaften Paare. -/
theorem paar (p q θ : ℤ) (geordnet : q < p) :
    fehler p q θ = if q < θ ∧ θ ≤ p then 0 else 1 := by
  unfold fehler
  split_ifs <;> omega

/-- Auch zwei jeweils korrekt geordnete Paare können unvereinbar sein.
Ist das p des ersten höchstens so groß wie das q des zweiten,
scheitert mindestens eines der beiden Paare. -/
theorem kreuz (p q r s θ : ℤ) (a : q < p) (b : s < r) (blockiert : p ≤ s) :
    ¬ (passt p q θ ∧ passt r s θ) ∧ 1 ≤ fehler p q θ + fehler r s θ := by
  rw [paar _ _ _ a, paar _ _ _ b]
  unfold passt
  split_ifs <;> omega

/-- Allgemeine Fehlerschranke ohne Doppelzählung von Einzelanforderungen.
Eine beliebige Bijektion e ordnet jedem p ein anderes oder dasselbe q zu.
Jeder so gefundene Konflikt erzwingt einen eigenen Einzelfehler. -/
theorem schranke (p q : I → ℤ) (e : Equiv.Perm I) (θ : ℤ) :
    (∑ i, if p i ≤ q (e i) then (1 : ℕ) else 0) ≤ ∑ i, fehler (p i) (q i) θ := by
  have umordnen : (∑ i, fehler (p i) (q (e i)) θ) = ∑ i, fehler (p i) (q i) θ := by
    simp only [fehler, sum_add_distrib]
    rw [Equiv.sum_comp e (fun i => if θ ≤ q i then (1 : ℕ) else 0)]
  rw [← umordnen]
  apply sum_le_sum
  intro i _
  split
  · exact einzeln _ _ _ ‹_›
  · exact Nat.zero_le _

/-- Rechenprobe für die vorgegebenen Werte der Zelle w bei kleiner
Schrift und bei „Now“. Die Herkunft der Zahlen ist keine Beweisaussage. -/
theorem beispiel_w (θ : ℤ) :
    ¬ (passt (-5460125408) (-5749159136) θ ∧ passt (-539372000) (-2451696608) θ) ∧
    1 ≤ fehler (-5460125408) (-5749159136) θ + fehler (-539372000) (-2451696608) θ :=
  kreuz _ _ _ _ _ (by decide) (by decide) (by decide)

end Research.ContextThreshold
