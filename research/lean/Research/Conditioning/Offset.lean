module

public import Mathlib

@[expose] public section

/-! LR-0087. A common positive brightness offset alone can make all
images pass a fixed cosine threshold. The amplitudes below are *before*
unit normalization. A separate positive scale for each image or mixture
is allowed. No experimental result is a premise. -/
namespace Research.Conditioning.Offset
open Finset

noncomputable section

variable {I : Type*} [Fintype I]

def product (x y : I → ℝ) := ∑ i, x i * y i
def length (x : I → ℝ) := Real.sqrt (product x x)
def cosine (x y : I → ℝ) := product x y / (length x * length y)
def floorCos (m M : ℝ) := 2*m*M / (m^2+M^2)
def scaledBox (m M : ℝ) (x : I → ℝ) :=
  ∃ a : ℝ, 0 < a ∧ ∀ i, x i ∈ Set.Icc (a*m) (a*M)

theorem contribution {m M x y : ℝ} (pos : 0 < m) (range : m ≤ M)
    (left : x ∈ Set.Icc m M) (right : y ∈ Set.Icc m M) :
    m*M*(x*x+y*y) ≤ (m^2+M^2)*(x*y) := by
  have a : 0 ≤ M*x-m*y := by nlinarith [left.1,right.2]
  have b : 0 ≤ M*y-m*x := by nlinarith [right.1,left.2]
  linarith [mul_nonneg a b]

omit [Fintype I] in
theorem blend {m M : ℝ} {x y : I → ℝ} (p : scaledBox m M x) (q : scaledBox m M y)
    {k : ℝ} (scale : 0 < k) : scaledBox m M (fun i => k*(7*x i+y i)) := by
  obtain ⟨a,pa,h⟩ := p
  obtain ⟨b,pb,g⟩ := q
  refine ⟨k*(7*a+b),by positivity,?_⟩
  intro i
  simp only [Set.mem_Icc,mul_assoc]
  constructor <;> apply mul_le_mul_of_nonneg_left _ scale.le <;>
    linarith [(h i).1,(h i).2,(g i).1,(g i).2]

omit [Fintype I] in
theorem initial {m M : ℝ} {x : I → ℝ} (input : ∀ i, x i ∈ Set.Icc m M)
    {k : ℝ} (scale : 0 < k) : scaledBox m M (fun i => k*x i) :=
  ⟨k,scale,fun i => ⟨mul_le_mul_of_nonneg_left (input i).1 scale.le,
                      mul_le_mul_of_nonneg_left (input i).2 scale.le⟩⟩

theorem positive_length [Nonempty I] {x : I → ℝ} (pos : ∀ i, 0 < x i) :
    0 < length x := by
  apply Real.sqrt_pos.mpr
  exact sum_pos (fun i _ => mul_pos (pos i) (pos i)) univ_nonempty

theorem squared (x : I → ℝ) : length x ^ 2 = product x x :=
  Real.sq_sqrt (sum_nonneg fun _ _ => mul_self_nonneg _)

theorem cosine_lower [Nonempty I] {m M : ℝ} (pos : 0 < m) (range : m ≤ M)
    {x y : I → ℝ} (left : ∀ i, x i ∈ Set.Icc m M) (right : ∀ i, y i ∈ Set.Icc m M) :
    floorCos m M ≤ cosine x y := by
  have high := pos.trans_le range
  have lx := positive_length (x := x) (fun i => pos.trans_le (left i).1)
  have ly := positive_length (x := y) (fun i => pos.trans_le (right i).1)
  have h := sum_le_sum (s := univ) (fun i _ => contribution pos range (left i) (right i))
  rw [← mul_sum,← mul_sum,sum_add_distrib] at h
  change m*M*(product x x + product y y) ≤ (m^2+M^2)*product x y at h
  rw [← squared,← squared] at h
  rw [floorCos,cosine,div_le_div_iff₀ (by positivity) (mul_pos lx ly)]
  linarith [mul_nonneg (mul_pos pos high).le (sq_nonneg (length x - length y))]

theorem length_scaled (x : I → ℝ) {k : ℝ} (pos : 0 < k) :
    length (fun i => k*x i) = k*length x := by
  have eq : product (fun i => k*x i) (fun i => k*x i) = k^2*product x x := by
    unfold product
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [length,eq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq pos.le]
  rfl

theorem cosine_scaled (x y : I → ℝ) {a b : ℝ} (pa : 0 < a) (pb : 0 < b) :
    cosine (fun i => a*x i) (fun i => b*y i) = cosine x y := by
  have eq : product (fun i => a*x i) (fun i => b*y i) = (a*b)*product x y := by
    unfold product
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [cosine,eq,length_scaled x pa,length_scaled y pb,mul_mul_mul_comm a (length x),
    mul_div_mul_left _ _ (mul_pos pa pb).ne']
  rfl

theorem cone_bound [Nonempty I] {m M : ℝ} (pos : 0 < m) (range : m ≤ M)
    {x y : I → ℝ} (left : scaledBox m M x) (right : scaledBox m M y) :
    floorCos m M ≤ cosine x y := by
  obtain ⟨a,pa,h⟩ := left
  obtain ⟨b,pb,g⟩ := right
  have recover (f : I → ℝ) (c : ℝ) (pc : 0 < c)
      (hf : ∀ i, f i ∈ Set.Icc (c*m) (c*M)) : ∀ i, f i/c ∈ Set.Icc m M := by
    intro i
    rw [Set.mem_Icc,le_div_iff₀ pc,div_le_iff₀ pc,mul_comm m,mul_comm M]
    exact hf i
  have lower := cosine_lower pos range (recover x a pa h) (recover y b pb g)
  have eq := cosine_scaled (fun i => x i/a) (fun i => y i/b) pa pb
  simp only [mul_div_cancel₀ _ pa.ne',mul_div_cancel₀ _ pb.ne'] at eq
  exact eq.symm ▸ lower

theorem bright [Nonempty I] {x y : I → ℝ} (left : scaledBox 165 255 x)
    (right : scaledBox 165 255 y) : 0.9 < cosine x y :=
  lt_of_lt_of_le (by norm_num [floorCos]) (cone_bound (by norm_num) (by norm_num) left right)

theorem intensity_cutoff {h : ℕ} (pos : 0 < h) :
    0.85 ≤ floorCos h (h+90) ↔ 114 ≤ h := by
  have hx : (0:ℝ) < h := by positivity
  rw [floorCos,le_div_iff₀ (by positivity)]
  constructor
  · intro test
    by_contra! low
    have hh : (h:ℝ) ≤ 113 := by exact_mod_cast (show h ≤ 113 by omega)
    nlinarith
  · intro high
    have hh : (114:ℝ) ≤ h := by exact_mod_cast high
    nlinarith

theorem sharp {m M : ℝ} (pos : 0 < m) (range : m ≤ M) :
    cosine (fun i : Bool => if i then m else M) (fun i => if i then M else m) = floorCos m M := by
  have high := pos.trans_le range
  have eq : Real.sqrt (m*m+M*M) * Real.sqrt (M*M+m*m) = m*m+M*M := by
    rw [add_comm (M*M),Real.mul_self_sqrt (by positivity)]
  simp only [cosine,product,length,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true]
  rw [eq,floorCos]
  ring

end
end Research.Conditioning.Offset
