import Research.Goals

/-! # Zuverlässige Trennung und Übertragung (LR-0007)

Die Reize sind vor den Zustandsquantoren festgelegt. Eine lernbare
Trennung darf eine Einübungsphase benötigen. -/

namespace Research

variable {Obs : Type}

def G1strong (s : System Obs) (gap : ℝ) : Prop :=
  0 < gap ∧ ∃ a b, a ≠ b ∧ ∀ st, s.Reachable st →
    gap ≤ |s.respond st a - s.respond st b|

def G1after (s : System Obs) (train : List Obs) (gap : ℝ) : Prop :=
  0 < gap ∧ ∃ a b, a ≠ b ∧ ∀ tail : List Obs,
    gap ≤ |s.respond (s.run (train ++ tail)) a - s.respond (s.run (train ++ tail)) b|

theorem G1strong_iff_empty {s : System Obs} {gap : ℝ} :
    G1strong s gap ↔ G1after s [] gap := by
  constructor
  · rintro ⟨hg, a, b, ne, h⟩
    exact ⟨hg, a, b, ne, fun _ => h _ (s.reachable_run _)⟩
  · rintro ⟨hg, a, b, ne, h⟩
    refine ⟨hg, a, b, ne, ?_⟩
    rintro _ ⟨xs, rfl⟩
    exact h xs

theorem G1after.implies_G1 {s : System Obs} {train : List Obs} {gap : ℝ}
    (h : G1after s train gap) : G1 s gap := by
  obtain ⟨hg, a, b, ne, sep⟩ := h
  exact ⟨hg, ⟨a, b, ne, _, s.reachable_run _, sep []⟩⟩

theorem G1strong.implies_G1 {s : System Obs} {gap : ℝ}
    (h : G1strong s gap) : G1 s gap :=
  (G1strong_iff_empty.mp h).implies_G1

/-- Zwei Messfehler kosten zusammen höchstens den doppelten Einzelbetrag. -/
theorem separation_under_error {a b x y gap ε : ℝ} (h : gap ≤ |a - b|)
    (hx : |a - x| ≤ ε) (hy : |b - y| ≤ ε) : gap - 2 * ε ≤ |x - y| := by
  have t := abs_sub_le x y b
  rw [abs_sub_comm y b] at t
  linarith [abs_sub_le a x b]

/-- G6 mit gemeinsamem Prüfort und einer nach dem Training erhaltenen Marge.
Die Neuheit bezieht sich auf das Training, nicht auf spätere Eingaben. -/
def G6stable (s : System Obs) (gap : ℝ) : Prop :=
  0 < gap ∧ ∃ (train : List Obs) (a b c : Obs), a ∈ train ∧ b ∈ train ∧
    c ∉ train ∧ a ≠ b ∧ ∀ tail : List Obs,
      let r := s.respond (s.run (train ++ tail))
      |r c - r a| + gap ≤ |r c - r b|

theorem G6stable.transfer {s : System Obs} {gap : ℝ} (h : G6stable s gap) :
    G6 s gap ∧ ∃ train, G1after s train gap := by
  obtain ⟨hg, xs, a, b, c, ha, hb, hc, ne, near⟩ := h
  have sep (tail : List Obs) :
      gap ≤ |s.respond (s.run (xs ++ tail)) a - s.respond (s.run (xs ++ tail)) b| := by
    let r := s.respond (s.run (xs ++ tail))
    have := near tail
    change |r c - r a| + gap ≤ |r c - r b| at this
    change gap ≤ |r a - r b|
    linarith [abs_sub_le (r c) (r a) (r b)]
  exact ⟨⟨hg, ⟨xs, a, b, c, ha, hb, hc, ne, ⟨_, s.reachable_run _, sep []⟩,
      ⟨_, s.reachable_run _, near []⟩⟩⟩, xs, hg, a, b, ne, sep⟩

end Research
