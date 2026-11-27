import Research.Model.Sequential

namespace Research
namespace Tam

open Filter

noncomputable section

/-! ## Die Zustandsfolge nach dem Erwerb von A -/

/-- Die Zustandsfolge nach dem Erwerb von A, gefolgt von `n` Schritten mit dem
Reiz `b`. -/
def abSeq (p : Params) (n : ℕ) : State :=
  ((system p).run [.a]).runList p (List.replicate n .b)

/-- Die Zustandsfolge des Systems ist die des Modells. -/
theorem runList_eq_runFrom (p : Params) (st : State) (e : List Obs) :
    st.runList p e = (system p).runFrom st e := by
  rfl

/-- Die Zustandsfolge `abSeq` ist genau der Zustand des Systems nach der
Reizfolge `[a]` gefolgt von `n` Schritten mit `b`. -/
theorem abSeq_eq_run (p : Params) (n : ℕ) :
    abSeq p n = (system p).run ([.a] ++ List.replicate n .b) := by
  simp only [abSeq]
  calc ((system p).run [.a]).runList p (List.replicate n .b)
      = (system p).runFrom ((system p).run [.a]) (List.replicate n .b) :=
          (runList_eq_runFrom _ _ _).symm
    _ = (system p).run ([.a] ++ List.replicate n .b) := by
          rw [System.run_append]

/-- **`n` Schritte mit demselben Reiz sind dasselbe wie `n` Schritte und
noch einer.** -/
theorem runList_replicate_succ (p : Params) (st : State) (n : ℕ) :
    st.runList p (List.replicate (n + 1) .b)
      = (st.runList p (List.replicate n .b)).advance p .b := by
  induction n generalizing st with
  | zero =>
      have h1 : (List.replicate (0 + 1) .b : List Obs) = .b :: List.replicate 0 .b :=
        List.replicate_succ ..
      rw [h1, runList_cons]
      simp only [List.replicate_zero, runList_nil]
  | succ n ih =>
      have hrep : (List.replicate (n + 2) .b : List Obs) = .b :: List.replicate (n + 1) .b :=
        List.replicate_succ ..
      have hback : st.runList p (List.replicate (n + 1) .b)
          = (st.advance p .b).runList p (List.replicate n .b) := by
        rw [List.replicate_succ, runList_cons]
      calc st.runList p (List.replicate (n + 2) .b)
          = (st.advance p .b).runList p (List.replicate (n + 1) .b) := by
              rw [hrep, runList_cons]
        _ = ((st.advance p .b).runList p (List.replicate n .b)).advance p .b := ih _
        _ = (st.runList p (List.replicate (n + 1) .b)).advance p .b := by
            rw [hback.symm]

/-- **Die Rekursion der Zustandsfolge.** -/
theorem abSeq_succ (p : Params) (n : ℕ) :
    abSeq p (n + 1) = (abSeq p n).advance p .b := by
  simp only [abSeq]
  exact runList_replicate_succ p _ n

/-! ## Das Abklingen der Spur -/

/-- **Die Spur klingt geometrisch ab.** -/
theorem runList_traceA_replicate (p : Params) (st : State) (n : ℕ) :
    (st.runList p (List.replicate n .b)).xA = p.rho ^ n * st.xA := by
  induction n generalizing st with
  | zero =>
      have h0 : (List.replicate 0 .b : List Obs) = [] := List.replicate_zero ..
      rw [h0, runList_nil]
      simp [pow_zero]
  | succ n ih =>
      have hrep : (List.replicate (n + 1) .b : List Obs) = .b :: List.replicate n .b :=
        List.replicate_succ ..
      rw [hrep, runList_cons, ih (st.advance p .b)]
      have hx : (st.advance p .b).xA = p.rho * st.xA := by
        simp [State.advance, State.traceA]
      rw [hx, pow_succ]
      ring

/-- **Die Spur des Kanals A nach `.a` und `n` Schritten mit `b`.** -/
theorem abSeq_traceA (p : Params) (hp : p.Valid) (n : ℕ) :
    (abSeq p n).xA = p.rho ^ n * p.peak := by
  simp only [abSeq]
  rw [runList_traceA_replicate]
  have hx : ((system p).run [.a]).xA = p.peak := by
    rw [run_a p hp]
  rw [hx]

/-- **Der präsynaptische Wert beim `(n+1)`-ten Schritt nach dem Erwerb.** -/
theorem abSeq_preA (p : Params) (hp : p.Valid) (n : ℕ) :
    (abSeq p n).traceA p .b = p.rho ^ (n + 1) * p.peak := by
  simp only [State.traceA]
  rw [abSeq_traceA p hp n]
  rw [pow_succ]
  ring

/-! ## Die Invariante -/

/-- Der Zustand `abSeq p n` erfüllt die Invariante des Modells. -/
theorem abSeq_inv (p : Params) (hp : p.Valid) (n : ℕ) : (abSeq p n).Inv p := by
  rw [abSeq_eq_run p n]
  exact inv_reachable hp (System.reachable_run (system p) ([.a] ++ List.replicate n .b))

/-! ## Der Lerndruck auf Kanal A -/

/-- **Der Lerndruck auf A ist nichtnegativ**, wenn die Spur die
Depressionsschwelle noch erreicht. -/
theorem abSeq_pressure_nonneg (p : Params) (hp : p.Valid) (n : ℕ)
    (h : p.theta ≤ p.rho ^ (n + 1) * p.peak) :
    0 ≤ (abSeq p n).delta p .b ((abSeq p n).traceA p .b) := by
  have hinv : (abSeq p n).Inv p := abSeq_inv p hp n
  have hd : 0 < (abSeq p n).drive p .b := drive_pos hp hinv (o := .b)
  have hpre : 0 ≤ (abSeq p n).traceA p .b - p.theta := by
    rw [abSeq_preA p hp n]
    linarith
  have he : 0 < p.eta := Params.eta_pos p hp
  unfold State.delta
  exact mul_nonneg (mul_nonneg (le_of_lt he) (le_of_lt hd)) hpre

/-- **Der Lerndruck auf A ist negativ**, wenn die Spur unter die
Depressionsschwelle gefallen ist. -/
theorem abSeq_pressure_neg (p : Params) (hp : p.Valid) (n : ℕ)
    (h : p.rho ^ (n + 1) * p.peak < p.theta) :
    (abSeq p n).delta p .b ((abSeq p n).traceA p .b) < 0 := by
  have hinv : (abSeq p n).Inv p := abSeq_inv p hp n
  have hd : 0 < (abSeq p n).drive p .b := drive_pos hp hinv (o := .b)
  have hpre : (abSeq p n).traceA p .b - p.theta < 0 := by
    rw [abSeq_preA p hp n]
    linarith
  have he : 0 < p.eta := Params.eta_pos p hp
  unfold State.delta
  exact mul_neg_of_pos_of_neg (mul_pos he hd) hpre

/-- **Im negativen Fall sinkt das Gewicht des Kanals A streng.** -/
theorem abSeq_wA_decreases (p : Params) (hp : p.Valid) (n : ℕ)
    (h : p.rho ^ (n + 1) * p.peak < p.theta)
    (hw : 0 < (abSeq p n).wA) :
    (abSeq p (n + 1)).wA < (abSeq p n).wA := by
  have hinv : (abSeq p n).Inv p := abSeq_inv p hp n
  have hδ : (abSeq p n).delta p .b ((abSeq p n).traceA p .b) < 0 :=
    abSeq_pressure_neg p hp n h
  have hwm : (abSeq p n).wA ≤ p.wMax := hinv.2.2.1
  rw [abSeq_succ]
  simp only [State.advance]
  exact clamp_lt_self hwm hδ hw

/-! ## Unvermeidliches Vergessen -/

/-- **Die Spur fällt zwangsläufig unter die Depressionsschwelle.** -/
theorem exists_n_trace_below (p : Params) (hp : p.Valid) (hθ : 0 < p.theta) :
    ∃ n : ℕ, 0 < n ∧ p.rho ^ n * p.peak < p.theta := by
  have ht : Tendsto (fun n : ℕ => p.rho ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (le_of_lt (Params.rho_pos p hp)) (Params.rho_lt_one p hp)
  have h2 : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, dist (p.rho ^ n) 0 < ε :=
    Metric.tendsto_atTop.mp ht
  obtain ⟨N, hN⟩ := h2 (p.theta / p.peak) (div_pos hθ (Params.peak_pos p hp))
  have hN' := hN N le_rfl
  have habs : |p.rho ^ N| < p.theta / p.peak := by
    simpa [Real.dist_eq] using hN'
  have hnonneg : 0 ≤ p.rho ^ N := pow_nonneg (le_of_lt (Params.rho_pos p hp)) N
  have hlt : p.rho ^ N < p.theta / p.peak := by
    rw [abs_of_nonneg hnonneg] at habs
    exact habs
  have hpk : 0 < p.peak := Params.peak_pos p hp
  have hprod : p.rho ^ N * p.peak < p.theta := by
    have := (lt_div_iff₀ hpk).mp hlt
    linarith
  refine ⟨N + 1, by omega, ?_⟩
  have hr1 : p.rho ≤ 1 := le_of_lt (Params.rho_lt_one p hp)
  have h1 : p.rho * p.peak ≤ 1 * p.peak :=
    mul_le_mul_of_nonneg_right hr1 (le_of_lt hpk)
  have h2' : p.rho ^ N * (p.rho * p.peak) ≤ p.rho ^ N * (1 * p.peak) :=
    mul_le_mul_of_nonneg_left h1 (pow_nonneg (le_of_lt (Params.rho_pos p hp)) N)
  have h3 : p.rho ^ N * (1 * p.peak) = p.rho ^ N * p.peak := by ring
  have h4 : p.rho ^ (N + 1) * p.peak = p.rho ^ N * (p.rho * p.peak) := by
    rw [pow_succ]
    ring
  linarith

/-- **Der Retention-Horizont ist endlich.** -/
theorem retention_horizon (p : Params) (hp : p.Valid) (hθ : 0 < p.theta) :
    ∃ n : ℕ, 0 < n ∧ p.rho ^ n * p.peak < p.theta ∧
      (abSeq p (n - 1)).delta p .b ((abSeq p (n - 1)).traceA p .b) < 0 := by
  obtain ⟨n, hn1, hn2⟩ := exists_n_trace_below p hp hθ
  have hbelow : p.rho ^ ((n - 1) + 1) * p.peak < p.theta := by
    have h : (n - 1) + 1 = n := by omega
    rw [h]
    exact hn2
  refine ⟨n, hn1, hn2, ?_⟩
  exact abSeq_pressure_neg p hp (n - 1) hbelow

/-! ## Die Bedeutung für G2 -/

/-- **Die Erhaltung über einen einzelnen Schritt ist keine dauerhafte
Speicherung.** -/
def NoDurableRetention (s : System Obs) (k : Channel) (env : List Obs) : Prop :=
  ∀ d > 0, ∃ tail : List Obs,
    |s.memory (s.run (env ++ tail)) k - s.memory s.initial k| < d

/-- **Die Depressionsstärke ist positiv.** -/
theorem depression_pos (p : Params) (hp : p.Valid) (hθ : 0 < p.theta) :
    0 < p.eta * p.d * p.theta / 2 := by
  have he : 0 < p.eta := Params.eta_pos p hp
  have hd : 0 < p.d := Params.d_pos p hp
  have h1 : 0 < p.eta * p.d * p.theta := mul_pos (mul_pos he hd) hθ
  exact div_pos h1 (by norm_num)

/-- **Der Lerndruck auf A ist nach unten beschränkt.** -/
theorem abSeq_pressure_le (p : Params) (hp : p.Valid) (hθ : 0 < p.theta) (n : ℕ)
    (hpre : p.rho ^ (n + 1) * p.peak ≤ p.theta / 2) :
    (abSeq p n).delta p .b ((abSeq p n).traceA p .b)
      ≤ -(p.eta * p.d * p.theta / 2) := by
  have hinv : (abSeq p n).Inv p := abSeq_inv p hp n
  have htrA := traceA_mem hp hinv.1 (o := .b)
  have htrB := traceB_mem hp hinv.1 (o := .b)
  have hdrive : p.d ≤ (abSeq p n).drive p .b := by
    unfold State.drive
    have h1 : 0 ≤ (abSeq p n).traceA p .b * (abSeq p n).wA := mul_nonneg htrA.1 hinv.2.1
    have h2 : 0 ≤ (abSeq p n).traceB p .b * (abSeq p n).wB :=
      mul_nonneg htrB.1 hinv.2.2.2.1
    linarith
  have he : 0 < p.eta := Params.eta_pos p hp
  have hX : (abSeq p n).traceA p .b - p.theta ≤ 0 := by
    rw [abSeq_preA p hp n]
    linarith
  have hA : p.eta * p.d ≤ p.eta * (abSeq p n).drive p .b :=
    mul_le_mul_of_nonneg_left hdrive (le_of_lt he)
  unfold State.delta
  calc p.eta * (abSeq p n).drive p .b * ((abSeq p n).traceA p .b - p.theta)
      = ((abSeq p n).traceA p .b - p.theta) * (p.eta * (abSeq p n).drive p .b) := by ring
    _ ≤ ((abSeq p n).traceA p .b - p.theta) * (p.eta * p.d) :=
        mul_le_mul_of_nonpos_left hA hX
    _ = p.eta * p.d * ((abSeq p n).traceA p .b - p.theta) := by ring
    _ ≤ p.eta * p.d * (-(p.theta / 2)) := by
        have hpre' : (abSeq p n).traceA p .b - p.theta ≤ -(p.theta / 2) := by
          rw [abSeq_preA p hp n]
          linarith
        exact mul_le_mul_of_nonneg_left hpre'
          (le_of_lt (mul_pos he (Params.d_pos p hp)))
    _ = -(p.eta * p.d * p.theta / 2) := by ring

/-- **Die Gewichtsschranke schneidet nur oben ab.** -/
theorem clamp_le_max0 {hi x : ℝ} : clamp 0 hi x ≤ max 0 x := by
  unfold clamp
  have h : min hi x ≤ x := min_le_right hi x
  exact max_le_max_left 0 h

/-- **Verschiebung unter `max 0`.**

Für `0 ≤ c` gilt `max 0 (max 0 a - c) = max 0 (a - c)`: die innere Kappung
kollabiert mit der äußeren. Das ist die zentrale Identität, mit der sich die
gleichmäßige Degradation des Gewichts von Kanal A durch Induktion zeigen läßt. -/
theorem max_zero_sub_max_zero {a c : ℝ} (hc : 0 ≤ c) :
    max 0 (max 0 a - c) = max 0 (a - c) := by
  by_cases h : 0 ≤ a
  · rw [max_eq_right h]
  · rw [max_eq_left (le_of_not_ge h)]
    have h1 : 0 - c ≤ 0 := by linarith
    rw [max_eq_left h1]
    have h2 : a - c ≤ 0 := by linarith
    rw [max_eq_left h2]

/-- **Ein Schritt mit genügend starkem negativem Druck senkt das Gewicht.** -/
theorem abSeq_wA_step (p : Params) (_hp : p.Valid) {n : ℕ} {c : ℝ} (_hc : 0 < c)
    (hδ : (abSeq p n).delta p .b ((abSeq p n).traceA p .b) ≤ -c) :
    (abSeq p (n + 1)).wA ≤ max 0 ((abSeq p n).wA - c) := by
  rw [abSeq_succ]
  simp only [State.advance]
  have hclamp : clamp 0 p.wMax ((abSeq p n).wA
        + (abSeq p n).delta p .b ((abSeq p n).traceA p .b))
      ≤ max 0 ((abSeq p n).wA
        + (abSeq p n).delta p .b ((abSeq p n).traceA p .b)) := clamp_le_max0
  have hsum : (abSeq p n).wA
      + (abSeq p n).delta p .b ((abSeq p n).traceA p .b)
      ≤ (abSeq p n).wA - c := by linarith
  calc clamp 0 p.wMax ((abSeq p n).wA
        + (abSeq p n).delta p .b ((abSeq p n).traceA p .b))
      ≤ max 0 ((abSeq p n).wA
        + (abSeq p n).delta p .b ((abSeq p n).traceA p .b)) := hclamp
    _ ≤ max 0 ((abSeq p n).wA - c) := by
        simpa only [max_comm] using (max_le_max_right 0 hsum)

/-- **Es gibt einen Index, ab dem die Spur dauerhaft unter der halben
Depressionsschwelle liegt.** -/
theorem exists_N_trace_le_half (p : Params) (hp : p.Valid) (hθ : 0 < p.theta) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → p.rho ^ (n + 1) * p.peak ≤ p.theta / 2 := by
  have hpk : 0 < p.peak := Params.peak_pos p hp
  have ht : Tendsto (fun n : ℕ => p.rho ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (le_of_lt (Params.rho_pos p hp)) (Params.rho_lt_one p hp)
  have h2 : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, dist (p.rho ^ n) 0 < ε :=
    Metric.tendsto_atTop.mp ht
  obtain ⟨N0, hN⟩ := h2 (p.theta / (2 * p.peak))
    (div_pos hθ (mul_pos (by norm_num) hpk))
  have hN' := hN N0 le_rfl
  have habs : |p.rho ^ N0| < p.theta / (2 * p.peak) := by
    simpa [Real.dist_eq] using hN'
  have hnonneg : 0 ≤ p.rho ^ N0 := pow_nonneg (le_of_lt (Params.rho_pos p hp)) N0
  have hlt : p.rho ^ N0 < p.theta / (2 * p.peak) := by
    rw [abs_of_nonneg hnonneg] at habs
    exact habs
  have hprod : p.rho ^ N0 * p.peak < p.theta / 2 := by
    have h2pk : 0 < 2 * p.peak := mul_pos (by norm_num) hpk
    have := (lt_div_iff₀ h2pk).mp hlt
    linarith
  refine ⟨N0, ?_⟩
  intro n hn
  have hr1 : p.rho ≤ 1 := le_of_lt (Params.rho_lt_one p hp)
  have hpow : p.rho ^ (n + 1 - N0) ≤ 1 :=
    pow_le_one₀ (le_of_lt (Params.rho_pos p hp)) hr1
  have hpow0 : 0 ≤ p.rho ^ (n + 1 - N0) := pow_nonneg (le_of_lt (Params.rho_pos p hp)) _
  have hsplit : p.rho ^ (n + 1) = p.rho ^ N0 * p.rho ^ (n + 1 - N0) := by
    rw [← pow_add]
    congr 1
    omega
  have hle : p.rho ^ (n + 1) ≤ p.rho ^ N0 := by
    rw [hsplit]
    calc p.rho ^ N0 * p.rho ^ (n + 1 - N0)
        ≤ p.rho ^ N0 * 1 := mul_le_mul_of_nonneg_left hpow
            (pow_nonneg (le_of_lt (Params.rho_pos p hp)) N0)
      _ = p.rho ^ N0 := by ring
  have : p.rho ^ (n + 1) * p.peak ≤ p.rho ^ N0 * p.peak :=
    mul_le_mul_of_nonneg_right hle (le_of_lt hpk)
  linarith

/-! ## Die gleichmäßige Degradation -/

/-- **Die Degradation des Gewichts schreitet gleichmäßig fort.**

Formal: für alle `m` gilt

```
(abSeq p (N + m)).wA ≤ max 0 ((abSeq p N).wA - m · c)
```

wobei `c = eta·d·theta/2` die (positive) Depressionsstärke ist. Die Form mit
`max 0` ist wesentlich: das Gewicht kann nicht negativ werden — ab dem
Schritt, in dem es die Null erreicht, bleibt es dort. -/
theorem abSeq_wA_bound (p : Params) (hp : p.Valid) (hθ : 0 < p.theta) (N : ℕ)
    (hN : ∀ n : ℕ, N ≤ n → p.rho ^ (n + 1) * p.peak ≤ p.theta / 2) :
    ∀ m : ℕ, (abSeq p (N + m)).wA
      ≤ max 0 ((abSeq p N).wA - (m : ℝ) * (p.eta * p.d * p.theta / 2)) := by
  have hc : 0 < p.eta * p.d * p.theta / 2 := depression_pos p hp hθ
  intro m
  induction m with
  | zero =>
      have hnonneg : 0 ≤ (abSeq p N).wA := (abSeq_inv p hp N).2.1
      have h1 : (abSeq p N).wA - ((0 : ℕ) : ℝ) * (p.eta * p.d * p.theta / 2)
          = (abSeq p N).wA := by simp
      rw [show N + 0 = N by omega, h1, max_eq_right hnonneg]
  | succ m ih =>
      have hδ : (abSeq p (N + m)).delta p .b ((abSeq p (N + m)).traceA p .b)
          ≤ -(p.eta * p.d * p.theta / 2) := by
        refine abSeq_pressure_le p hp hθ (N + m) ?_
        exact hN (N + m) (by omega)
      have hstep : (abSeq p (N + m + 1)).wA
          ≤ max 0 ((abSeq p (N + m)).wA - (p.eta * p.d * p.theta / 2)) :=
        abSeq_wA_step p hp hc hδ
      have hstep' : (abSeq p (N + (m + 1))).wA
          ≤ max 0 ((abSeq p (N + m)).wA - (p.eta * p.d * p.theta / 2)) := by
        simpa only [Nat.add_assoc] using hstep
      have hmono : max 0 ((abSeq p (N + m)).wA - (p.eta * p.d * p.theta / 2))
          ≤ max 0 (max 0 ((abSeq p N).wA - (m : ℝ) * (p.eta * p.d * p.theta / 2))
              - (p.eta * p.d * p.theta / 2)) := by
        apply max_le_max_left 0
        linarith [ih]
      have hcollapse : max 0 (max 0 ((abSeq p N).wA
                - (m : ℝ) * (p.eta * p.d * p.theta / 2))
              - (p.eta * p.d * p.theta / 2))
          = max 0 ((abSeq p N).wA - (m : ℝ) * (p.eta * p.d * p.theta / 2)
              - (p.eta * p.d * p.theta / 2)) :=
        max_zero_sub_max_zero (a := (abSeq p N).wA - (m : ℝ) * (p.eta * p.d * p.theta / 2))
          (c := p.eta * p.d * p.theta / 2) (le_of_lt hc)
      have hfinal : max 0 ((abSeq p N).wA - (m : ℝ) * (p.eta * p.d * p.theta / 2)
              - (p.eta * p.d * p.theta / 2))
          = max 0 ((abSeq p N).wA - ((m + 1 : ℕ) : ℝ) * (p.eta * p.d * p.theta / 2)) := by
        congr 1
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
          rw [← Nat.succ_eq_add_one, Nat.cast_succ]
        rw [hcast]
        ring
      calc (abSeq p (N + (m + 1))).wA
          ≤ max 0 ((abSeq p (N + m)).wA - (p.eta * p.d * p.theta / 2)) := hstep'
        _ ≤ max 0 (max 0 ((abSeq p N).wA - (m : ℝ) * (p.eta * p.d * p.theta / 2))
              - (p.eta * p.d * p.theta / 2)) := hmono
        _ = max 0 ((abSeq p N).wA - (m : ℝ) * (p.eta * p.d * p.theta / 2)
              - (p.eta * p.d * p.theta / 2)) := hcollapse
        _ = max 0 ((abSeq p N).wA - ((m + 1 : ℕ) : ℝ) * (p.eta * p.d * p.theta / 2)) := hfinal

/-- **Der Inhalt von A geht auf Null.**

Das ist die vollständige Form des unvermeidlichen Vergessens: nicht nur der
Lerndruck wird negativ — das Gewicht des Kanals A fällt tatsächlich auf Null,
und damit ist die zuerst gelernte Assoziation vollständig verschwunden. -/
theorem abSeq_wA_zero (p : Params) (hp : p.Valid) (hθ : 0 < p.theta) :
    ∃ n : ℕ, (abSeq p n).wA = 0 := by
  obtain ⟨N, hN⟩ := exists_N_trace_le_half p hp hθ
  have hc : 0 < p.eta * p.d * p.theta / 2 := depression_pos p hp hθ
  obtain ⟨m, hm⟩ := exists_nat_gt
    ((abSeq p N).wA / (p.eta * p.d * p.theta / 2) + 1)
  have hmc : (m : ℝ) * (p.eta * p.d * p.theta / 2) > (abSeq p N).wA := by
    have h1 : (abSeq p N).wA / (p.eta * p.d * p.theta / 2) + 1 < (m : ℝ) := hm
    have h2 : (m : ℝ) * (p.eta * p.d * p.theta / 2)
        > ((abSeq p N).wA / (p.eta * p.d * p.theta / 2) + 1)
          * (p.eta * p.d * p.theta / 2) := by
      exact mul_lt_mul_of_pos_right h1 hc
    have h3 : ((abSeq p N).wA / (p.eta * p.d * p.theta / 2) + 1)
          * (p.eta * p.d * p.theta / 2)
        = (abSeq p N).wA + (p.eta * p.d * p.theta / 2) := by
      have hne : p.eta * p.d * p.theta / 2 ≠ 0 := ne_of_gt hc
      calc _ = ((abSeq p N).wA / (p.eta * p.d * p.theta / 2))
              * (p.eta * p.d * p.theta / 2)
            + (p.eta * p.d * p.theta / 2) := by ring
        _ = (abSeq p N).wA + (p.eta * p.d * p.theta / 2) := by
          rw [div_mul_cancel₀ _ hne]
    linarith
  have hbound : (abSeq p (N + m)).wA
      ≤ max 0 ((abSeq p N).wA - (m : ℝ) * (p.eta * p.d * p.theta / 2)) :=
    abSeq_wA_bound p hp hθ N hN m
  have hnonneg : 0 ≤ (abSeq p (N + m)).wA := (abSeq_inv p hp (N + m)).2.1
  have hmax0 : max 0 ((abSeq p N).wA - (m : ℝ) * (p.eta * p.d * p.theta / 2)) = 0 := by
    have : (abSeq p N).wA - (m : ℝ) * (p.eta * p.d * p.theta / 2) ≤ 0 := by linarith
    exact max_eq_left this
  rw [hmax0] at hbound
  exact ⟨N + m, le_antisymm hbound hnonneg⟩

/-- **Für den Kanal A ist die dauerhafte Erhaltung im TAM ausgeschlossen.**

Beliebig lange Fortsetzungen mit dem Reiz `b` bringen den Inhalt des Kanals A
unter jede positive Schranke — die zuerst gelernte Assoziation geht
zwangsläufig vollständig verloren. -/
theorem tam_no_durable_retention_A (p : Params) (hp : p.Valid) (hθ : 0 < p.theta) :
    NoDurableRetention (system p) 0 ([.a] : List Obs) := by
  intro d hd
  obtain ⟨n, hn⟩ := abSeq_wA_zero p hp hθ
  refine ⟨List.replicate n .b, ?_⟩
  have hmem : (system p).memory
        ((system p).run (([.a] : List Obs) ++ List.replicate n .b)) 0
      = (abSeq p n).wA := by
    rw [← abSeq_eq_run p n, mem0]
  have hinit : (system p).memory (system p).initial 0 = 0 := mem_initial0 p
  rw [hmem, hn, hinit]
  simp only [sub_zero, abs_of_nonneg (le_refl 0)]
  linarith

end
end Tam
end Research
