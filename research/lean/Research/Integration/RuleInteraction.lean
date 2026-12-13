import Research.Dependencies
import Research.Model.Horizon
import Research.Scaling.DevelopmentTime
import Research.Integration.MechanismNecessity

/-! # Persistenz und Korrektur im Zwei-Assoziations-Modell

LR-0011 behandelt den Kanal A nach genau einem A-Reiz. Hier ist die
Lerngeschichte beliebig. Eine einzige Pausenlänge genügt für beide Kanäle
und alle erreichbaren Startzustände bei festen gültigen Parametern. -/

namespace Research.Tam

variable {p : Params}

private theorem idle_traces (st : State) (n : ℕ) :
    let t := (system p).runFrom st (List.replicate n .idle)
    t.xA = p.rho^n * st.xA ∧ t.xB = p.rho^n * st.xB := by
  induction n generalizing st with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, System.runFrom_cons]
    simpa [State.advance, State.traceA, State.traceB, pow_succ, mul_assoc]
      using ih (st.advance p .idle)

private theorem pressure (hp : p.Valid) (hθ : 0 < p.theta)
    {st : State} (inv : st.Inv p) (x : ℝ) (low : x ≤ p.theta / 2) :
    st.delta p .idle x ≤ -(p.eta * p.d * p.theta / 2) := by
  have ha := mul_nonneg (traceA_mem hp inv.1 (o := .idle)).1 inv.2.1
  have hb := mul_nonneg (traceB_mem hp inv.1 (o := .idle)).1 inv.2.2.2.1
  have hd : p.d ≤ st.drive p .idle := by unfold State.drive; linarith
  calc
    _ ≤ p.eta * p.d * (x - p.theta) :=
      mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hd (p.eta_pos hp).le)
        (by linarith)
    _ ≤ p.eta * p.d * (-(p.theta/2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos (p.eta_pos hp) (p.d_pos hp)).le
    _ = _ := by ring

/-- Ein gleich langer Leerlauf löscht sämtliche Gewichte, auch nach
gemischten Reizfolgen. Die Spuren selbst dürfen dabei noch positiv sein. -/
theorem idle_reset (hp : p.Valid) (hθ : 0 < p.theta) :
    ∃ t : ℕ, ∀ prior : List Obs, ∀ k,
      (system p).memory ((system p).run (prior ++ List.replicate t .idle)) k = 0 := by
  obtain ⟨N, small⟩ := exists_N_trace_le_half p hp hθ
  obtain ⟨t, extinct⟩ := Scaling.clipped_extinction (N := N) (bound := p.wMax)
    (depression_pos p hp hθ)
  refine ⟨t, ?_⟩
  intro prior k
  let st := fun n => (system p).run (prior ++ List.replicate n .idle)
  have inv (n) : (st n).Inv p := inv_reachable hp (System.reachable_run _ _)
  have next (n) : st (n+1) = (st n).advance p .idle := by
    unfold st
    rw [List.replicate_succ', ← List.append_assoc, System.run_append, System.runFrom_singleton]
  have low (n) (hn : N ≤ n) :
      (st n).traceA p .idle ≤ p.theta / 2 ∧ (st n).traceB p .idle ≤ p.theta / 2 := by
    have tr := idle_traces (p := p) ((system p).run prior) n
    have start := (inv_reachable hp ((system p).reachable_run prior)).1
    have le (x : ℝ) (hx : x ≤ p.peak) :
        p.rho * (p.rho^n * x) ≤ p.theta / 2 := by
      rw [← mul_assoc, ← pow_succ']
      exact (mul_le_mul_of_nonneg_left hx (pow_nonneg (p.rho_pos hp).le _)).trans (small n hn)
    unfold st
    rw [System.run_append]
    simp only [State.traceA, State.traceB, tr.1, tr.2]
    exact ⟨le _ start.2.1, le _ start.2.2.2⟩
  match k with
  | 0 =>
    apply extinct (fun n => (st n).wA) (fun n => ⟨(inv n).2.1, (inv n).2.2.1⟩)
    intro n hn
    rw [next]
    apply clamp_le_max0.trans
    exact max_le_max le_rfl (by linarith [pressure hp hθ (inv n) _ (low n hn).1])
  | 1 =>
    apply extinct (fun n => (st n).wB) (fun n => (inv n).2.2.2)
    intro n hn
    rw [next]
    apply clamp_le_max0.trans
    exact max_le_max le_rfl (by linarith [pressure hp hθ (inv n) _ (low n hn).2])
  | _ + 2 => rfl

theorem positive_threshold_no_G2 (hp : p.Valid) (hθ : 0 < p.theta) (gap : ℝ) :
    ¬ G2 (system p) gap := by
  obtain ⟨t, reset⟩ := idle_reset hp hθ
  rintro ⟨hg, ⟨w⟩⟩
  have kept := w.persists (List.replicate t .idle)
  have zero : (system p).memory (system p).initial w.k = 0 := by
    match w.k with
    | 0 | 1 | _ + 2 => rfl
  rw [reset, zero, sub_self, abs_zero] at kept
  exact hg.not_ge kept

/-- A und B, gefolgt von n weiteren Reizen im selben Wechsel. -/
def rehearsal : ℕ → List Obs
  | 0 => [.a, .b]
  | n+1 => rehearsal n ++ [if n % 2 = 0 then .a else .b]

/-- Bei ununterbrochenem Wechsel ist die Grenze für das erste Reizpaar
bereits scharf für jeden späteren Zeitpunkt, einschließlich der Schritte
zwischen zwei Paaren. Gemessen wird die volle Erwerbsmarge. -/
theorem rehearsal_iff (hp : p.Valid) :
    (∀ n, let st := (system p).run (rehearsal n)
          p.gap ≤ st.wA ∧ p.gap ≤ st.wB) ↔ p.theta ≤ p.rho * p.peak := by
  constructor
  · intro h
    exact le_of_not_gt (fun loss => (run_ab_wA_lt hp loss).not_ge (h 0).1)
  intro survives n
  suffices strong : ∀ t, let st := (system p).run (rehearsal t)
                        (p.gap ≤ st.wA ∧ p.gap ≤ st.wB) ∧
                        (if t % 2 = 0 then st.xB else st.xA) = p.peak from (strong n).1
  intro t
  induction t with
  | zero => exact ⟨⟨run_ab_wA_ge hp survives, run_ab_wB_ge hp⟩, rfl⟩
  | succ t ih =>
    let st := (system p).run (rehearsal t)
    let o : Obs := if t % 2 = 0 then .a else .b
    have inv := inv_reachable hp ((system p).reachable_run (rehearsal t))
    have previous : (if t % 2 = 0 then st.xB else st.xA) = p.peak := ih.2
    have traces : p.theta ≤ st.traceA p o ∧ p.theta ≤ st.traceB p o ∧
        (if (t+1) % 2 = 0 then st.traceB p o else st.traceA p o) = p.peak := by
      by_cases even : t % 2 = 0
      · rw [ite_eq_left even] at previous
        simp only [o, ite_eq_left even, ite_eq_right (show (t+1) % 2 ≠ 0 by omega),
          State.traceA, State.traceB, previous]
        exact ⟨(p.theta_lt_peak hp).le, survives, trivial⟩
      · rw [ite_eq_right even] at previous
        simp only [o, ite_eq_right even, ite_eq_left (show (t+1) % 2 = 0 by omega),
          State.traceA, State.traceB, previous]
        exact ⟨survives, (p.theta_lt_peak hp).le, trivial⟩
    have pos (x : ℝ) (hx : p.theta ≤ x) : 0 ≤ st.delta p o x :=
      mul_nonneg (mul_pos (p.eta_pos hp) (drive_pos hp inv)).le (sub_nonneg.mpr hx)
    rw [rehearsal, System.run_append, System.runFrom_singleton]
    exact ⟨⟨ih.1.1.trans (clamp_ge_self inv.2.1 inv.2.2.1 (pos _ traces.1)),
      ih.1.2.trans (clamp_ge_self inv.2.2.2.1 inv.2.2.2.2 (pos _ traces.2.1))⟩, traces.2.2⟩

/-- Bei Schwelle null können sämtliche erreichbaren Gewichte nur wachsen. -/
theorem zero_threshold_monotone (hp : p.Valid) (hz : p.theta = 0)
    (st : State) (hr : (system p).Reachable st) (o : Obs) (k : Channel) :
    (system p).memory st k ≤ (system p).memory (st.advance p o) k := by
  have inv := inv_reachable hp hr
  have pos (x : ℝ) (hx : 0 ≤ x) : 0 ≤ st.delta p o x := by
    unfold State.delta
    rw [hz, sub_zero]
    exact mul_nonneg (mul_pos (p.eta_pos hp) (drive_pos hp inv)).le hx
  match k with
  | 0 => exact clamp_ge_self inv.2.1 inv.2.2.1 (pos _ (traceA_mem hp inv.1).1)
  | 1 => exact clamp_ge_self inv.2.2.2.1 inv.2.2.2.2 (pos _ (traceB_mem hp inv.1).1)
  | _ + 2 => exact le_rfl

/-- Zwei gleichzeitig abfragbare Kanäle mit der modellinternen Erwerbsschwelle. -/
def stored (p : Params) (i : Fin 2) (st : State) : Prop :=
  p.gap ≤ (system p).memory st i.val

theorem zero_threshold_joint (hp : p.Valid) (hz : p.theta = 0) :
    ∀ tail : List Obs, ∀ i, stored p i ((system p).run ([.a, .b] ++ tail)) := by
  intro tail i
  rw [System.run_append]
  apply holds_after_tail (system p) (stored p i)
    (fun st hr h o => h.trans (zero_threshold_monotone hp hz st hr o i.val))
    ((system p).reachable_run _)
  fin_cases i
  · exact run_ab_wA_ge hp (by rw [hz]; exact mul_nonneg (p.rho_pos hp).le (p.peak_pos hp).le)
  · exact run_ab_wB_ge hp

theorem joint_iff_zero (hp : p.Valid) :
    JointLearning (system p) (stored p) ↔ p.theta = 0 := by
  constructor
  · rintro ⟨_, _, train, keep⟩
    by_contra hn
    obtain ⟨t, reset⟩ := idle_reset hp (lt_of_le_of_ne (p.theta_nonneg hp) (Ne.symm hn))
    have h := keep (List.replicate t .idle) 0
    unfold stored at h
    rw [reset] at h
    exact (p.gap_pos hp).not_ge h
  · intro hz
    refine ⟨inferInstance, ?_, [.a, .b], zero_threshold_joint hp hz⟩
    intro i
    fin_cases i <;> exact (p.gap_pos hp).not_ge

/-- Eine exakte Parametergrenze für den bisherigen Sollzustand G5. -/
theorem G5_iff_zero (hp : p.Valid) :
    (∃ gap, G5 (system p) gap) ↔ p.theta = 0 := by
  constructor
  · rintro ⟨gap, h⟩
    exact le_antisymm (le_of_not_gt (fun hθ =>
      positive_threshold_no_G2 hp hθ gap (G5_implies_G2 h))) (p.theta_nonneg hp)
  · intro hz
    have pos := p.gap_pos hp
    have first : |(system p).memory ((system p).run [.a]) 0 -
        (system p).memory (system p).initial 0| ≥ p.gap := by
      rw [mem0, run_a_wA p hp, mem0, initial_wA, sub_zero, abs_of_pos pos]
    have kept (tail : List Obs) (i : Fin 2) :
        |(system p).memory ((system p).run ([.a, .b] ++ tail)) i.val -
          (system p).memory (system p).initial i.val| ≥ p.gap := by
      have zero : (system p).memory (system p).initial i.val = 0 := by fin_cases i <;> rfl
      rw [zero, sub_zero]
      exact (zero_threshold_joint hp hz tail i).trans (le_abs_self _)
    refine ⟨p.gap, pos, ⟨[.a], [.b], 0, 1, by decide, first, kept [] 0, kept [] 1,
      fun tail => kept tail 0, .a, .b, by decide, ?_⟩⟩
    refine ⟨_, (system p).reachable_run [.a], ?_⟩
    rw [respA, respB, run_a_wA p hp, run_a_wB p hp, sub_zero, abs_of_pos pos]

/-- G5 und eine echte Revision nach G9 sind hier für kein gültiges
Parameterset gleichzeitig möglich, unabhängig von der Wahl des Protokolls. -/
theorem no_G5_and_G9 (hp : p.Valid) {gap : ℝ} (learn : G5 (system p) gap)
    (a b : Channel) (write : Bool → Obs) (hold : Obs) (n : ℕ) (margin : ℝ) :
    ¬ G9 (system p) a b write hold n margin := by
  intro revise
  obtain ⟨st, hr, o, drop⟩ := revise.requires_decrease
  exact (zero_threshold_monotone hp ((G5_iff_zero hp).mp ⟨gap, learn⟩) st hr o b).not_gt drop

end Research.Tam
