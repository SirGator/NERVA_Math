module

public import Research.Conditioning.Branch

@[expose] public section

/-! LR-0087. Repeated activations of the same stable key and intervals
when that key is not written. Durations count events or idle ticks
as stated by each recurrence. No branch replacement is allowed. -/
namespace Research.Conditioning.Timescales
open Branch LocalDynamics.Association Filter Topology

noncomputable section

def train (v : Memory) (s : ℝ) (n : ℕ) : Memory :=
  ⟨trace (1/2) v.fast (rest s) n,trace (7/8) v.slow (rest s) n⟩
def pause (v : Memory) (n : ℕ) : Memory := ⟨(3/4:ℝ)^n*v.fast,v.slow⟩
def carry (n : ℕ) : ℝ := ((1/2:ℝ)^n + (7/8:ℝ)^n)/2

theorem train_step (v : Memory) (s : ℝ) (n : ℕ) :
    train v s (n+1) = write s (train v s n) := rfl

theorem idle_step (v : Memory) (n : ℕ) : pause v (n+1) = idle (pause v n) := by
  simp only [pause,idle,Memory.mk.injEq,pow_succ]
  exact ⟨by ring,trivial⟩

theorem decomposition (v : Memory) (s : ℝ) (n : ℕ) :
    read (train v s n) = rest s +
      ((1/2:ℝ)^n*(v.fast-rest s)+(7/8:ℝ)^n*(v.slow-rest s))/2 := by
  simp only [Branch.read,train,closed]
  ring

theorem uniform_start (x s : ℝ) (n : ℕ) :
    read (train ⟨x,x⟩ s n) = rest s + carry n * (x-rest s) := by
  rw [decomposition]
  unfold carry
  ring

theorem two_rates {n : ℕ} (nonempty : 0 < n) :
    (1/2:ℝ)^n < carry n ∧ carry n < (7/8:ℝ)^n := by
  have lt := pow_lt_pow_left₀ (by norm_num : (1/2:ℝ)<7/8) (by norm_num) nonempty.ne'
  unfold carry
  constructor <;> linarith

theorem carry_falls (n : ℕ) : carry (n+1) < carry n := by
  simp only [carry,pow_succ]
  linarith [show (0:ℝ)<(1/2:ℝ)^n by positivity,show (0:ℝ)<(7/8:ℝ)^n by positivity]

theorem held_reduces {x s : ℝ} (high : rest s < x) (n : ℕ) :
    read (train ⟨x,x⟩ s (n+1)) < read (train ⟨x,x⟩ s n) := by
  rw [uniform_start,uniform_start]
  exact add_lt_add_right (mul_lt_mul_of_pos_right (carry_falls n) (sub_pos.mpr high)) _

theorem asymptote (v : Memory) (s : ℝ) :
    Tendsto (fun n => read (train v s n)) atTop (𝓝 (rest s)) := by
  simp_rw [decomposition]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (v.fast-rest s)
  have k := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num)).mul_const (v.slow-rest s)
  simpa using (((h.add k).div_const 2).const_add (rest s))

theorem pause_formula (v : Memory) (k : ℕ) :
    read (pause v k) = v.slow/2 + (3/4:ℝ)^k * (v.fast/2) := by
  simp only [Branch.read,pause]
  ring

theorem lasting (v : Memory) (pos : 0 ≤ v.fast) (k : ℕ) :
    v.slow/2 ≤ read (pause v k) := by
  rw [pause_formula]
  exact le_add_of_nonneg_right (by positivity)

theorem pause_limit (v : Memory) :
    Tendsto (fun n => read (pause v n)) atTop (𝓝 (v.slow/2)) := by
  simp_rw [pause_formula]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_const (v.fast/2)
  simpa using h.const_add (v.slow/2)

theorem persistent_after_failure (k : ℕ) :
    (1/16:ℝ) ≤ read (pause (write 0 ⟨0,0⟩) k) := by
  have h := lasting (write 0 ⟨0,0⟩) (by norm_num [write,mix,rest]) k
  convert h using 1
  norm_num [write,mix,rest]

theorem return_after_pause (s : ℝ) (k : ℕ) :
    read (write s (pause ⟨1,1⟩ k)) =
      (7 + 4*(3/4:ℝ)^k + 5*rest s)/16 := by
  simp only [Branch.read,write,mix,pause]
  ring

theorem mixed_direction :
    read (write (1/2) ⟨1,1⟩) < read ⟨1,1⟩ ∧
    read (pause ⟨1,1⟩ 10) < read (write (1/2) (pause ⟨1,1⟩ 10)) := by
  norm_num [Branch.read,write,pause,rest,mix]

end
end Research.Conditioning.Timescales
