import Mathlib

/-!
H198. Eine freie Wahl im ersten Fehlerfenster. Verglichen werden
zwei Rechnungen ab demselben Vorzustand. Die übrigen Ränge müssen
im Messprotokoll nachweislich übereinstimmen. Das Ausblenden eines
Signalwegs allein garantiert diese Voraussetzung nicht.

Wie in H168 zählt nur ein eindeutiger aktiver Sieger. Hier vergleichen
wir die drei Messwerte aus route_regulation.decode unmittelbar. Die
Aufgabenfolge gehört zur nachträglichen Prüfung und fehlt im Dekodierer.
Die Rechnung sagt keine Fortsetzung nach einer anderen Taste voraus.
-/
namespace Research.FirstError

abbrev Rang := ℕ ×ₗ ℤ ×ₗ ℕ

def rang (impulse erster kern : ℕ) : Rang :=
  toLex (impulse, toLex (-(erster : ℤ), kern))

theorem vergleich (n t a m u b : ℕ) :
    rang n t a < rang m u b ↔
      n < m ∨ (n = m ∧ (u < t ∨ (t = u ∧ a < b))) := by
  simp [rang, Prod.Lex.toLex_lt_toLex]

variable {J : Type} {r s : J → Rang} {a b c p q : J}

def sieg (r : J → Rang) (p : J) :=
  0 < (ofLex (r p)).1 ∧ ∀ j, j ≠ p → r j < r p

noncomputable def decode (r : J → Rang) : Option J := by
  classical
  exact if h : ∃ p, sieg r p then some h.choose else none

theorem eindeutig (hp : sieg r p) (hq : sieg r q) : p = q := by
  by_contra h
  exact (hp.2 q (Ne.symm h)).not_ge (hq.2 p h).le

theorem wahl : decode r = some p ↔ sieg r p := by
  unfold decode
  split
  next h =>
    constructor
    · intro he
      rw [← Option.some.inj he]
      exact h.choose_spec
    · exact fun hp => congrArg some (eindeutig h.choose_spec hp)
  next h => exact iff_of_false (by simp) fun hp => h ⟨p, hp⟩

/-- Für endlich viele Bahnen entspricht diese Wahl der Prüfung
des größten Tupels auf positive Impulszahl und genau ein Vorkommen. -/
theorem maximum [Fintype J] :
    decode r = some p ↔ 0 < (ofLex (r p)).1 ∧ (∀ j, r j ≤ r p) ∧
      (Finset.univ.filter fun j => r j = r p).card = 1 := by
  classical
  rw [wahl, Finset.card_eq_one]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun j => ?_, p, ?_⟩
    · by_cases he : j = p
      · exact le_of_eq (congrArg r he)
      · exact (h j he).le
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun he => by_contradiction fun hn => (h j hn).ne he, congrArg r⟩
  · rintro ⟨hp, h, k, hk⟩
    refine ⟨hp, fun j hj => lt_of_le_of_ne (h j) fun he => ?_⟩
    have eq (i : J) (hi : r i = r p) : i = k := by
      rw [← Finset.mem_singleton, ← hk]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    exact hj ((eq j he).trans (eq p rfl).symm)

/-- Außerhalb der einzelnen Bahn a bleibt das ganze Tupel gleich.
Der Rang von a selbst darf beliebig steigen oder fallen. -/
def nur (r s : J → Rang) (a : J) := ∀ j, j ≠ a → s j = r j

theorem wechsel (fest : nur r s a) (alt : decode r = some p) (neu : decode s = some q)
    (anders : p ≠ q) : p = a ∨ q = a := by
  by_contra! h
  have ho := (wahl.mp alt).2 q anders.symm
  have hn := (wahl.mp neu).2 p anders
  rw [fest p h.1, fest q h.2] at hn
  exact ho.not_ge hn.le

def zweite (r : J → Rang) (a b : J) :=
  0 < (ofLex (r b)).1 ∧ ∀ j, j ≠ a → j ≠ b → r j < r b

/-- Die ursprüngliche Wahl wiederholt a. Für die verlangte andere
Taste b muss ihr unveränderter Rang strikt zwischen dem abgesenkten
und dem ursprünglichen Rang von a liegen. Zudem muss sie allein
an der Spitze der übrigen Bahnen stehen und gefeuert haben. -/
theorem korrektur (fest : nur r s a) (alt : decode r = some a) (anders : b ≠ a) :
    decode s = some b ↔ zweite r a b ∧ s a < r b ∧ r b < r a := by
  rw [wahl, sieg, fest b anders]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨⟨hp, fun j ja jb => ?_⟩, h a anders.symm, (wahl.mp alt).2 b anders⟩
    rw [← fest j ja]
    exact h j jb
  · rintro ⟨⟨hp, h⟩, ha, _⟩
    refine ⟨hp, fun j jb => ?_⟩
    by_cases ja : j = a
    · exact ja.symm ▸ ha
    rw [fest j ja]
    exact h j ja jb

/-- Entfallen sämtliche Impulse der Wiederholung, genügt der
eindeutige aktive zweite Platz. Verbleibende Kernankünfte auf der
stummen Bahn können eine aktive andere Taste nicht überstimmen. -/
theorem stumm (fest : nur r s a) (alt : decode r = some a) (anders : b ≠ a)
    (still : (ofLex (s a)).1 = 0) : decode s = some b ↔ zweite r a b := by
  rw [korrektur fest alt anders]
  refine ⟨And.left, fun h => ⟨h, ?_, (wahl.mp alt).2 b anders⟩⟩
  exact Prod.Lex.lt_iff.mpr (Or.inl (still.symm ▸ h.1))

/-- Bei zwei gleichrangigen Spitzen der übrigen Bahnen bleiben
nur die erneute Wahl von a oder eine Pause möglich. -/
theorem gleichstand (fest : nur r s a) (hb : b ≠ a) (hc : c ≠ a) (hbc : b ≠ c)
    (gleich : r b = r c) (oben : ∀ j, j ≠ a → r j ≤ r b) :
    decode s = none ∨ decode s = some a := by
  cases h : decode s with
  | none => exact Or.inl rfl
  | some j =>
    by_cases ja : j = a
    · exact Or.inr (congrArg some ja)
    have vor := (wahl.mp h).2
    rw [fest j ja] at vor
    by_cases jb : j = b
    · have hlt := vor c (jb.symm ▸ hbc.symm)
      rw [fest c hc, ← gleich] at hlt
      exact False.elim (hlt.not_ge (oben j ja))
    · have hlt := vor b (Ne.symm jb)
      rw [fest b hb] at hlt
      exact False.elim (hlt.not_ge (oben j ja))

/-- Ändert sich stattdessen der Rang der geforderten Taste selbst,
kann sie aus einem Gleichstand auf Platz zwei an die Spitze gelangen. -/
theorem andere_bahn :
    let vorher : Fin 3 → Rang := fun i => rang (if i = 0 then 2 else 1) 3 8
    let nachher : Fin 3 → Rang := fun i => if i = 1 then rang 3 3 8 else vorher i
    nur vorher nachher 1 ∧ vorher 1 = vorher 2 ∧
      decode vorher = some 0 ∧ decode nachher = some 1 := by
  dsimp only
  rw [wahl, wahl]
  refine ⟨fun j hj => ?_, rfl, ⟨by decide, fun j hj => ?_⟩, ⟨by decide, fun j hj => ?_⟩⟩
  · simp [hj]
  · fin_cases j <;> simp_all [vergleich]
  · fin_cases j <;> simp_all [vergleich]

end Research.FirstError
