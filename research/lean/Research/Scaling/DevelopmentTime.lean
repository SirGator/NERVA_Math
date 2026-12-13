import Research.Integration.JointReachability

/-! # Zeit, Blockaden und Verlust bei beliebig vielen Kanälen -/

namespace Research.Scaling

open Filter

variable {Obs : Type}

/-- Ein vorwärts abgeschlossener Bereich, der den Start enthält, schließt
alle außerhalb liegenden Ziele auch bei beliebig langer Entwicklung aus. -/
theorem invariant_blocks (s : System Obs) (safe target : s.State → Prop)
    (start : safe s.initial)
    (step : ∀ st, s.Reachable st → safe st → ∀ o, safe (s.advance st o))
    (exclude : ∀ st, safe st → ¬ target st) :
    ¬ ∃ train, target (s.run train) := by
  rintro ⟨train, hit⟩
  exact exclude _ (holds_after_tail s safe step s.reachable_initial start train) hit

/-- Exakter Rest eines alten Beitrags bei konstanter Lernrate. -/
theorem geometric_residue (η : ℝ) (w : ℕ → ℝ)
    (update : ∀ n, w (n+1) = (1-η) * w n) (n : ℕ) :
    w n = (1-η)^n * w 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [update, ih, pow_succ']; ring

/-- Die alte Komponente verschwindet im Grenzwert. -/
theorem residue_tends_to_zero {η : ℝ} (pos : 0 < η) (lt : η < 1)
    (w : ℕ → ℝ) (update : ∀ n, w (n+1) = (1-η) * w n) :
    Tendsto w atTop (nhds 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr lt.le) (show 1-η < 1 by linarith)
  have he : w = fun n => (1-η)^n * w 0 := funext (geometric_residue η w update)
  simpa only [zero_mul, ← he] using h.mul_const (w 0)

/-- Wenn ein wiederholbarer Fremdreiz die Abweichung vom Startwert auf
jedem Kanal kontrahiert, ist G2 für keine positive Schwelle möglich.
Die Raten dürfen kanalabhängig sein. Es gibt keine Dimensionsschranke. -/
theorem contraction_no_G2 (s : System Obs)
    (contract : ∀ k, ∃ (o : Obs) (q : ℝ), 0 ≤ q ∧ q < 1 ∧
      ∀ st, s.Reachable st →
        |s.memory (s.advance st o) k - s.memory s.initial k| ≤
          q * |s.memory st k - s.memory s.initial k|) (d : ℝ) :
    ¬ G2 s d := by
  rintro ⟨hd, ⟨w⟩⟩
  obtain ⟨o, q, lo, hi, shrink⟩ := contract w.k
  let diff := fun st => |s.memory st w.k - s.memory s.initial w.k|
  have bound (st : s.State) (hr : s.Reachable st) (n : ℕ) :
      diff (s.runFrom st (List.replicate n o)) ≤ q^n * diff st := by
    induction n generalizing st with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, System.runFrom_cons, pow_succ, mul_assoc]
      exact (ih _ (s.reachable_advance hr o)).trans
        (mul_le_mul_of_nonneg_left (shrink st hr) (pow_nonneg lo n))
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one lo hi).mul_const (diff (s.run w.env))
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (show 0 * diff (s.run w.env) < d by
    simpa))).exists
  have kept := w.persists (List.replicate n o)
  rw [System.run_append] at kept
  exact (not_lt_of_ge kept) ((bound _ (s.reachable_run w.env) n).trans_lt hn)

/-- Endlicher Verlust bei gekappter, additiver Depression nach einer
Anlaufzeit. Der Zeithorizont hängt nur von den gemeinsamen Schranken ab. -/
theorem clipped_extinction {N : ℕ} {bound c : ℝ} (hc : 0 < c) :
    ∃ t : ℕ, ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n ∧ w n ≤ bound) →
      (∀ n ≥ N, w (n+1) ≤ max 0 (w n - c)) → w t = 0 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (bound / c)
  refine ⟨N + m, ?_⟩
  intro w bounds step
  have estimate (k : ℕ) : w (N + k) ≤ max 0 (bound - k*c) := by
    induction k with
    | zero => simpa using (bounds N).2.trans (le_max_right 0 bound)
    | succ k ih =>
      refine (step (N+k) (by omega)).trans ?_
      rw [Nat.cast_succ]
      rcases le_total 0 (bound - k*c) with h | h
      · rw [max_eq_right h] at ih
        exact max_le_max le_rfl (by linarith)
      · rw [max_eq_left h] at ih
        exact max_le (le_max_left _ _) ((show w (N+k) - c ≤ 0 by linarith).trans
          (le_max_left _ _))
  have last := estimate m
  rw [max_eq_left (sub_nonpos.mpr ((div_lt_iff₀ hc).mp hm).le)] at last
  exact le_antisymm last (bounds _).1

end Research.Scaling
