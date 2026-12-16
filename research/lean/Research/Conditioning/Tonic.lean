module

public import Mathlib

@[expose] public section

/-! LR-0087. Reduced geometry of the laboratory raster. Each prototype
has a common positive coefficient on 64 context sites, zero on the
other two disjoint cues, and seven optional marks bounded by that
coefficient. Repeating each channel three times cancels in a cosine.
The bounds do not apply to a general desktop. -/
namespace Research.Conditioning.Tonic
open Finset

structure Pattern where
  cue : ℝ
  mark : Fin 7 → ℝ
  positive : 0 < cue
  bounded : ∀ i, mark i ∈ Set.Icc (0:ℝ) cue

noncomputable section

def binary (bits : Fin 7 → Bool) : Pattern :=
  ⟨1,fun i => if bits i then 1 else 0,one_pos,by intro i; split <;> norm_num⟩

/-- A positive rescaling of the 7:1 blend of prototypes in one cone.
This includes normalizing the result by its nonzero length. -/
def blend (p q : Pattern) (scale : ℝ) (positive : 0 < scale) : Pattern where
  cue := scale * (7*p.cue + q.cue)
  mark i := scale * (7*p.mark i + q.mark i)
  positive := by have := p.positive; have := q.positive; positivity
  bounded i := by
    obtain ⟨a,b⟩ := p.bounded i
    obtain ⟨c,d⟩ := q.bounded i
    exact ⟨mul_nonneg positive.le (by linarith),mul_le_mul_of_nonneg_left (by linarith) positive.le⟩

def dots (p q : Pattern) := ∑ i, p.mark i * q.mark i
def length (p : Pattern) := Real.sqrt (64*p.cue*p.cue + dots p p)
def score (same : Bool) (p q : Pattern) :=
  ((if same then 64*p.cue*q.cue else 0) + dots p q) / (length p * length q)

theorem dot_bounds (p q : Pattern) : dots p q ∈ Set.Icc (0:ℝ) (7*p.cue*q.cue) := by
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (p.bounded i).1 (q.bounded i).1
  · have h := sum_le_sum (s := (univ : Finset (Fin 7))) fun i _ =>
      mul_le_mul (p.bounded i).2 (q.bounded i).2 (q.bounded i).1 p.positive.le
    simpa [dots,mul_assoc] using h

theorem length_bounds (p : Pattern) :
    length p ∈ Set.Icc (8*p.cue) (Real.sqrt 71*p.cue) := by
  have pos := p.positive
  have val := dot_bounds p p
  have eq : length p ^ 2 = 64*p.cue*p.cue + dots p p :=
    Real.sq_sqrt (by nlinarith [val.1])
  have nn : 0 ≤ length p := Real.sqrt_nonneg _
  constructor
  · rw [← sq_le_sq₀ (by positivity) nn]
    nlinarith [val.1]
  · rw [← sq_le_sq₀ nn (by positivity),mul_pow,Real.sq_sqrt (by norm_num)]
    nlinarith [val.2]

theorem length_positive (p : Pattern) : 0 < length p :=
  lt_of_lt_of_le (mul_pos (by norm_num) p.positive) (length_bounds p).1

theorem same_lower (p q : Pattern) : (64:ℝ)/71 ≤ score true p q := by
  have pos := p.positive
  have h := mul_le_mul (length_bounds p).2 (length_bounds q).2
    (length_positive q).le (by positivity)
  rw [mul_mul_mul_comm,← pow_two,Real.sq_sqrt (by norm_num)] at h
  simp only [score,↓reduceIte]
  rw [div_le_div_iff₀ (by norm_num) (mul_pos (length_positive p) (length_positive q))]
  nlinarith [(dot_bounds p q).1]

theorem other_upper (p q : Pattern) : score false p q ≤ (7:ℝ)/64 := by
  have pos := q.positive
  have h := mul_le_mul (length_bounds p).1 (length_bounds q).1
    (by positivity) (length_positive p).le
  simp only [score,Bool.false_eq_true,↓reduceIte,zero_add]
  rw [div_le_div_iff₀ (mul_pos (length_positive p) (length_positive q)) (by norm_num)]
  nlinarith [(dot_bounds p q).2]

theorem fixed_threshold (same : Bool) (p q : Pattern) :
    0.85 ≤ score same p q ↔ same = true := by
  cases same
  · simp only [Bool.false_eq_true,iff_false]
    linarith [other_upper p q]
  · simp only [iff_true]
    linarith [same_lower p q]

theorem stable_reuse (old exampleView probe : Pattern) {c : ℝ} (pos : 0 < c) :
    score false (blend old exampleView c pos) probe < 0.85 ∧
    0.85 < score true (blend old exampleView c pos) probe := by
  constructor <;> linarith [other_upper (blend old exampleView c pos) probe,
    same_lower (blend old exampleView c pos) probe]

theorem small_error {same : Bool} (p q : Pattern) (seen : ℝ)
    (close : |seen-score same p q| ≤ 1/20) : 0.85 ≤ seen ↔ same = true := by
  cases same
  · simp only [Bool.false_eq_true,iff_false]
    linarith [(abs_le.mp close).2,other_upper p q]
  · simp only [iff_true]
    linarith [(abs_le.mp close).1,same_lower p q]

end
end Research.Conditioning.Tonic
