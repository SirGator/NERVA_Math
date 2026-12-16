module

public import Research.LocalDynamics.Association

@[expose] public section

/-! LR-0087. One local branch. A write requires a copy and the
branch of the *preceding* tonic image. The read key may differ.
The phasic drive is a scalar sum, never an externally scored outcome. -/
namespace Research.Conditioning.Branch
open LocalDynamics.Association

structure Memory where
  fast : ℝ
  slow : ℝ

noncomputable section

def valid (v : Memory) := v.fast ∈ Set.Icc (0:ℝ) 1 ∧ v.slow ∈ Set.Icc (0:ℝ) 1
def rest (s : ℝ) := 1/(1+4*s)
def read (v : Memory) := (v.fast+v.slow)/2
def write (s : ℝ) (v : Memory) : Memory :=
  ⟨mix (1/2) v.fast (rest s),mix (7/8) v.slow (rest s)⟩
def idle (v : Memory) : Memory := ⟨3/4*v.fast,v.slow⟩

theorem residual_box {s : ℝ} (pos : 0 ≤ s) : rest s ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨by unfold rest; positivity,
    (div_le_one (by linarith : 0 < 1+4*s)).mpr (by linarith)⟩

theorem reversed {s t : ℝ} (pos : 0 ≤ s) (more : s < t) : rest t < rest s :=
  one_div_lt_one_div_of_lt (by linarith : 0 < 1+4*s) (by linarith)

theorem half_response {s : ℝ} (pos : 0 ≤ s) : rest s ≤ 1/2 ↔ 1/4 ≤ s := by
  rw [rest,div_le_div_iff₀ (by linarith) (by norm_num)]
  constructor <;> intro h <;> linarith

theorem residual_gain {s z : ℝ} (base : 0 ≤ s) (add : 0 ≤ z) :
    rest s - rest (s+z) = 4*z/((1+4*s)*(1+4*(s+z))) := by
  have a : 0 < 1+4*s := by linarith
  have b : 0 < 1+4*(s+z) := by linarith
  unfold rest
  field_simp
  ring

theorem identical_sum (x y : ℝ) : rest (x+y) = rest (y+x) := by rw [add_comm]

theorem write_box {v : Memory} {s : ℝ} (old : valid v) (incoming : 0 ≤ s) :
    valid (write s v) := by
  have b := residual_box incoming
  have h : rest s ∈ Set.Icc (0:ℝ) 1 := ⟨b.1.le,b.2⟩
  exact ⟨invariant (by norm_num) old.1 h,invariant (by norm_num) old.2 h⟩

theorem idle_box {v : Memory} (old : valid v) : valid (idle v) := by
  refine ⟨⟨?_,?_⟩,old.2⟩ <;> simp only [idle] <;> linarith [old.1.1,old.1.2]

theorem read_box {v : Memory} (old : valid v) : read v ∈ Set.Icc (0:ℝ) 1 := by
  unfold read
  constructor <;> linarith [old.1.1, old.1.2, old.2.1, old.2.2]

theorem local_step (s : ℝ) (v : Memory) :
    (write s v).fast = v.fast + (rest s-v.fast)/2 ∧
    (write s v).slow = v.slow + (rest s-v.slow)/8 := by
  simp only [write,mix]
  constructor <;> ring

theorem equilibrium (v : Memory) (s : ℝ) :
    write s v = v ↔ v.fast = rest s ∧ v.slow = rest s := by
  obtain ⟨a,b⟩ := local_step s v
  constructor
  · intro same
    rw [same] at a b
    constructor <;> linarith
  · rintro ⟨x,y⟩
    rw [← x] at a
    rw [← y] at b
    cases v with
    | mk f l =>
      simp only [Memory.mk.injEq,write,mix] at *
      constructor <;> linarith

theorem read_delta (s : ℝ) (v : Memory) :
    read (write s v) - read v = (5*rest s - 4*v.fast - v.slow)/16 := by
  simp only [read,write,mix]
  ring

theorem reduction_iff (s : ℝ) (v : Memory) :
    read (write s v) < read v ↔ 5*rest s < 4*v.fast + v.slow := by
  have h := read_delta s v
  constructor <;> intro a <;> linarith

theorem from_zero {s : ℝ} (nonnegative : 0 ≤ s) :
    0 < read (write s ⟨0,0⟩) := by
  have h := read_delta s ⟨0,0⟩
  have zero : read ⟨0,0⟩ = 0 := by norm_num [read]
  simp only [zero] at h
  linarith [(residual_box nonnegative).1]

theorem idle_drop (v : Memory) : read v - read (idle v) = v.fast/8 := by
  simp only [read,idle]
  ring

theorem return_contrast (v : Memory) {s t : ℝ} (pos : 0 ≤ s) (higher : s < t) :
    read (write t v) < read (write s v) := by
  linarith [read_delta t v,read_delta s v,reversed pos higher]

end
end Research.Conditioning.Branch
