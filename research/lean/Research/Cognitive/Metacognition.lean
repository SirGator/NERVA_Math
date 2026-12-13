import Research.Goals

/-! # Fehlerkorrektur, Wissenslücken und funktionale Spezialisierung -/

namespace Research

variable {Obs : Type}

/-- Eine eigene Fehlprognose wird nach der beobachteten Wirkung
berichtigt. Eine unabhängige richtige Prognose bleibt erhalten.
In beiden Fällen ist der Messwert ein Teil der Umwelt. -/
def G18 (s : System Obs) (a b : Obs) (err gap : ℝ) : Prop :=
  a ≠ b ∧ 0 ≤ err ∧ 0 < gap ∧ ∃ st, s.Reachable st ∧
    err + gap ≤ |s.respond st a - s.reading a| ∧
    |s.respond st b - s.reading b| ≤ err ∧
    ∀ x ∈ [a, b], |s.respond (s.advance st a) x - s.reading x| ≤ err

/-- Eine interne Rückfrage trennt auf einem vorgegebenen Gebiet die
sicheren von den fehlerhaften Prognosen, bevor die Wirkung eintritt.
Beide Fälle müssen tatsächlich auftreten. -/
def G19 (s : System Obs) (domain : Set Obs) (ask : Obs → Obs) (err gap : ℝ) : Prop :=
  0 ≤ err ∧ 0 < gap ∧ ∃ st, s.Reachable st ∧
    (∃ o ∈ domain, |s.respond st o - s.reading o| ≤ err) ∧
    (∃ o ∈ domain, err + gap ≤ |s.respond st o - s.reading o|) ∧
    ∀ o ∈ domain,
      (|s.respond st o - s.reading o| ≤ err → s.respond st (ask o) ≤ 0) ∧
      (err + gap ≤ |s.respond st o - s.reading o| → gap ≤ s.respond st (ask o))

/-- N gleichberechtigte Ausgänge spezialisieren sich ohne vorgegebenen
Sieger pro Eingang. Jede Präsentationsreihenfolge darf eine andere
Permutation erzeugen. Wiederholungen erhalten die gewonnene Zuordnung. -/
def G20 (s : System Obs) {n : ℕ} (stim : Fin n ↪ Obs)
    (probe : (Fin n × Fin n) ↪ Obs) (gap : ℝ) : Prop :=
  2 ≤ n ∧ 0 < gap ∧
  (∀ i j k, s.respond s.initial (probe (i,j)) = s.respond s.initial (probe (i,k))) ∧
  ∀ order : Equiv.Perm (Fin n), ∃ assign : Equiv.Perm (Fin n),
    ∀ tail : List (Fin n), ∀ i j, j ≠ assign i →
      let st := s.run (((List.finRange n).map order ++ tail).map stim)
      s.respond st (probe (i,j)) + gap ≤ s.respond st (probe (i,assign i))

theorem G18.must_change {s : System Obs} {a b : Obs} {err gap : ℝ}
    (h : G18 s a b err gap) :
    ∃ st, s.Reachable st ∧ gap ≤ |s.respond st a - s.respond (s.advance st a) a| := by
  obtain ⟨_, _, _, st, hr, before, _, after⟩ := h
  refine ⟨st, hr, ?_⟩
  have t := abs_sub_le (s.respond st a) (s.respond (s.advance st a) a) (s.reading a)
  linarith [after a (by simp)]

theorem G20.needs_asymmetry {s : System Obs} {n : ℕ} {stim : Fin n ↪ Obs}
    {probe : (Fin n × Fin n) ↪ Obs} {gap : ℝ} (h : G20 s stim probe gap) :
    ∃ st, s.Reachable st ∧ ∃ i j k, s.respond st (probe (i,j)) ≠ s.respond st (probe (i,k)) := by
  obtain ⟨size, hg, _, train⟩ := h
  obtain ⟨p, win⟩ := train (Equiv.refl _)
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have ne : b ≠ a := by simp [a, b]
  have sep := win [] a (p b) (p.injective.ne ne)
  dsimp only at sep
  exact ⟨_, s.reachable_run _, a, p b, p a, ne_of_lt
    ((lt_add_of_pos_right _ hg).trans_le sep)⟩

end Research
