module

public import Research.Conditioning.Timescales

@[expose] public section

/-! LR-0087. Fixed winners for the duration of a comparison. The input
key for writing is distinct from the possibly different read key.
Reassignment and loss of a winner violate the isolation hypothesis. -/
namespace Research.Conditioning.Context
open Branch Timescales Filter Topology

noncomputable section

variable {K : Type*} [DecidableEq K]

def tick (bank : K → Memory) (target : Option K) (s : ℝ) (i : K) :=
  if target = some i then write s (bank i) else idle (bank i)

theorem target_read (bank : K → Memory) (k : K) (s : ℝ) :
    tick bank (some k) s k = write s (bank k) := by simp [tick]

theorem other_key (bank : K → Memory) {i j : K} (distinct : i ≠ j) (s : ℝ) :
    tick bank (some i) s j = idle (bank j) := by simp [tick,distinct]

theorem inactive_retains (bank : K → Memory) (target : Option K) (k : K)
    (miss : target ≠ some k) (s : ℝ) :
    (tick bank target s k).slow = (bank k).slow := by simp [tick,miss,idle]

theorem protected_interval (b : ℕ → K → Memory) (target : ℕ → Option K)
    (drive : ℕ → ℝ) (step : ∀ t, b (t+1) = tick (b t) (target t) (drive t))
    (k : K) (n : ℕ) (isolated : ∀ i < n, target i ≠ some k) :
    b n k = pause (b 0 k) n := by
  induction n with
  | zero => simp [pause]
  | succ n ih =>
    rw [step,idle_step,← ih (fun i hi => isolated i (by omega))]
    simp [tick,isolated n (by omega)]

def leakPause (v : Memory) (k : ℕ) : Memory :=
  ⟨(3/4:ℝ)^k*v.fast,(15/16:ℝ)^k*v.slow⟩

theorem leak_step (v : Memory) (k : ℕ) :
    (leakPause v (k+1)).slow = 15/16*(leakPause v k).slow := by
  simp only [leakPause,pow_succ]
  ring

theorem leak_gap (v : Memory) (k : ℕ) :
    read (pause v k) - read (leakPause v k) = (1-(15/16:ℝ)^k)*v.slow/2 := by
  simp only [Branch.read,pause,leakPause]
  ring

theorem leak_loses {v : Memory} (present : 0 < v.slow) {k : ℕ} (unused : 0 < k) :
    read (leakPause v k) < read (pause v k) := by
  rw [← sub_pos,leak_gap]
  have lt := pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 15/16) (by norm_num) unused.ne'
  exact div_pos (mul_pos (sub_pos.mpr lt) present) (by norm_num)

theorem leak_limit (v : Memory) :
    Tendsto (fun n => read (leakPause v n)) atTop (𝓝 0) := by
  have a := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_const v.fast
  have b := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 15/16) (by norm_num)).mul_const v.slow
  simpa [Branch.read,leakPause] using (a.add b).div_const 2

theorem fast_limit (v : Memory) :
    Tendsto (fun n => (pause v n).fast) atTop (𝓝 0) := by
  simpa [pause] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_const v.fast

/-- Two memories trained identically on a conflicting context become
indistinguishable at either register in the limit. -/
theorem shared_gap (v w : Memory) (s : ℝ) (n : ℕ) :
    read (train v s n) - read (train w s n) =
      ((1/2:ℝ)^n*(v.fast-w.fast)+(7/8:ℝ)^n*(v.slow-w.slow))/2 := by
  rw [decomposition,decomposition]
  ring

theorem merging (v w : Memory) (s : ℝ) :
    Tendsto (fun n => read (train v s n) - read (train w s n)) atTop (𝓝 0) := by
  simpa using (asymptote v s).sub (asymptote w s)

theorem shared_conflict {u v radius : ℝ} (far : 2*radius < v-u) :
    ¬ ∃ score : ℝ, |score-u| ≤ radius ∧ |score-v| ≤ radius := by
  rintro ⟨score,a,b⟩
  linarith [(abs_le.mp a).2,(abs_le.mp b).1]

/-- On a familiar branch the old readout can survive, but after a
winner switch the same probe could read a newly created zero trace. -/
theorem lost_access :
    ∃ bank : Bool → Memory, (bank true).slow = 1 ∧ read (bank true) = 1 ∧
      read (bank false) = 0 :=
  ⟨fun b => if b then ⟨1,1⟩ else ⟨0,0⟩,by norm_num [Branch.read]⟩

end
end Research.Conditioning.Context
