import Research.Model.PathUpdate

/-! Second-course learning at a fixed set of contacts.
All step comparisons use the same winner and its signed difference
from the teacher. They refer to exact arithmetic. -/
namespace Research.ContinualReader

open Research.PathUpdate
open Finset

variable {n : ℕ}

def gain (k : ℕ) : ℚ := 1 / (1 + k : ℚ)

theorem gain_bounds (k : ℕ) : 0 < gain k ∧ gain k ≤ 1 := by
  have hn : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  unfold gain
  exact ⟨div_pos zero_lt_one (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

theorem gain_order {j k : ℕ} (h : j < k) : gain k < gain j := by
  have hn : (0 : ℚ) ≤ j := Nat.cast_nonneg j
  have hj : (j : ℚ) < k := Nat.cast_lt.mpr h
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

def direction (m d : Vec n) : Vec n := fun i => m i * d i

def room (m d : Vec n) := dot (direction m d) d

def localStep (w m d : Vec n) (gap : ℚ) :=
  change w (direction m d) (rate gap (room m d))

def flatStep (w m d : Vec n) (gap : ℚ) :=
  change w d (min gap (room m d) / energy d)

theorem room_nonneg (m d : Vec n) (hm : ∀ i, 0 ≤ m i) : 0 ≤ room m d := by
  unfold room direction dot
  exact sum_nonneg fun i _ => by
    dsimp
    rw [mul_assoc]
    exact mul_nonneg (hm i) (mul_self_nonneg _)

theorem room_limit (m d : Vec n) (hm : ∀ i, m i ≤ 1) : room m d ≤ energy d := by
  unfold room direction energy dot
  exact sum_le_sum fun i _ => by
    dsimp
    rw [mul_assoc]
    exact mul_le_of_le_one_left (mul_self_nonneg _) (hm i)

theorem blocked_iff (m d : Vec n) (hm : ∀ i, 0 ≤ m i) :
    room m d = 0 ↔ ∀ i, m i = 0 ∨ d i = 0 := by
  have nn (i : Fin n) : 0 ≤ m i * d i * d i := by
    rw [mul_assoc]
    exact mul_nonneg (hm i) (mul_self_nonneg _)
  unfold room dot direction
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => nn i)]
  simp [mul_eq_zero]

theorem local_bounded (m d : Vec n) (gap : ℚ) (hm : ∀ i, 0 ≤ m i) (hg : 0 ≤ gap) :
    0 ≤ rate gap (room m d) ∧ rate gap (room m d) ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg hg (room_nonneg _ _ hm)),min_le_left _ _⟩

theorem capped_distance (gap b : ℚ) (hg : 0 ≤ gap) (hb : 0 ≤ b) :
    rate gap b * b = min gap b := by
  rcases hb.eq_or_lt with h|h
  · rw [← h, min_eq_right hg, mul_zero]
  · unfold rate
    by_cases small : gap ≤ b
    · rw [min_eq_left small, min_eq_right ((div_le_one h).mpr small), div_mul_cancel₀ _ h.ne']
    · have large := (not_le.mp small).le
      rw [min_eq_right large,min_eq_left ((one_le_div h).mpr large),one_mul]

theorem local_distance (w m d : Vec n) (gap : ℚ) (hm : ∀ i, 0 ≤ m i) (hg : 0 ≤ gap) :
    dot (localStep w m d gap) d = dot w d + min gap (room m d) := by
  unfold localStep
  rw [response,← capped_distance gap (room m d) hg (room_nonneg m d hm)]
  rfl

theorem sufficient_room (w m d : Vec n) (gap : ℚ) (hm : ∀ i, 0 ≤ m i) (hg : 0 ≤ gap) :
    dot w d + gap ≤ dot (localStep w m d gap) d ↔ gap ≤ room m d := by
  rw [local_distance w m d gap hm hg]
  simp

theorem no_direction (w m d : Vec n) (gap : ℚ) (h : room m d = 0) :
    localStep w m d gap = w := by
  funext i
  simp [localStep,change,rate,h]

theorem flat_distance (w m d : Vec n) (gap : ℚ) (hg : 0 ≤ gap) :
    dot (flatStep w m d gap) d = dot w d + min gap (room m d) := by
  unfold flatStep
  rw [response]
  by_cases h : energy d = 0
  · have hd := (cancelled d).mp h
    have hz : room m d = 0 := by simp [room,direction,dot,hd]
    simp [h,hz,min_eq_right hg]
  · change dot w d + _ * energy d = _
    rw [div_mul_cancel₀ _ h]

theorem equal_progress (w m d : Vec n) (gap : ℚ) (hm : ∀ i, 0 ≤ m i) (hg : 0 ≤ gap) :
    dot (localStep w m d gap) d = dot (flatStep w m d gap) d := by
  rw [local_distance w m d gap hm hg,flat_distance w m d gap hg]

theorem old_reading (w m d v : Vec n) (gap : ℚ) :
    dot (localStep w m d gap) v =
    dot w v + rate gap (room m d) * dot (direction m d) v :=
  response _ _ _ _

theorem cross_effect (w m d v : Vec n) (gap : ℚ) (hs : 0 < rate gap (room m d)) :
    dot (localStep w m d gap) v < dot w v ↔ dot (direction m d) v < 0 :=
  interference _ _ _ _ hs

/-- An adjustment v pays one unit per squared change at an unused contact.
At count k the price of the same change is multiplied by k+1. -/
def cost (m v : Vec n) : ℚ := ∑ i, v i ^ 2 / m i

theorem count_price (k : ℕ) (u : ℚ) : u^2 / gain k = (1 + k : ℚ) * u^2 := by
  simp [gain,mul_comm]

theorem cost_nonneg (m v : Vec n) (hm : ∀ i, 0 < m i) : 0 ≤ cost m v :=
  sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hm i).le

theorem cost_zero_iff (m v : Vec n) (hm : ∀ i, 0 < m i) :
    cost m v = 0 ↔ ∀ i, v i = 0 := by
  unfold cost
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hm i).le)]
  simp [div_eq_zero_iff,fun i => (hm i).ne']

def move (m d : Vec n) (s : ℚ) : Vec n := fun i => s * direction m d i

theorem weighted_identity (m d v : Vec n) (s : ℚ) (hm : ∀ i, 0 < m i) :
    cost m v = cost m (fun i => v i - move m d s i) +
      2 * s * dot v d - s^2 * room m d := by
  simp only [cost,move,direction,room,dot,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hn := (hm i).ne'
  field_simp
  ring

theorem cost_move (m d : Vec n) (s : ℚ) (hm : ∀ i, 0 < m i) :
    cost m (move m d s) = s^2 * room m d := by
  simp only [cost,move,direction,room,dot,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hn := (hm i).ne'
  field_simp

theorem least_cost (m d v : Vec n) (gap : ℚ) (hm : ∀ i, 0 < m i) (hg : 0 ≤ gap)
    (covers : min gap (room m d) ≤ dot v d) :
    cost m (move m d (rate gap (room m d))) + cost m (fun i =>
       v i - move m d (rate gap (room m d)) i) ≤ cost m v := by
  have nn := fun i => (hm i).le
  let s := rate gap (room m d)
  have pos : 0 ≤ s := (local_bounded _ _ _ nn hg).1
  have touch : s * room m d = min gap (room m d) :=
    capped_distance gap (room m d) hg (room_nonneg _ _ nn)
  have h := mul_le_mul_of_nonneg_left (le_trans touch.le covers) pos
  rw [cost_move m d _ hm, weighted_identity m d v s hm]
  unfold s at *
  linarith

theorem unique_move (m d v : Vec n) (gap : ℚ) (hm : ∀ i, 0 < m i) (hg : 0 ≤ gap)
    (covers : min gap (room m d) ≤ dot v d)
    (cheap : cost m v ≤ cost m (move m d (rate gap (room m d)))) :
    v = move m d (rate gap (room m d)) := by
  have bound := least_cost m d v gap hm hg covers
  have z := cost_nonneg m (fun i => v i - move m d (rate gap (room m d)) i) hm
  have eq := (cost_zero_iff m _ hm).mp (le_antisymm (by linarith : cost m
    (fun i => v i - move m d (rate gap (room m d)) i) ≤ 0) z)
  exact funext fun i => sub_eq_zero.mp (eq i)

/-- Active features of this reading have no plastic contacts.
The vector v can also represent a difference of two complete paths. -/
def Guard (m v : Vec n) := ∀ i, m i = 0 ∨ v i = 0

theorem guarded_projection (m v d : Vec n) (h : Guard m v) :
    dot (direction m d) v = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rcases h i with hz | hz <;> simp [direction,hz]

theorem guarded_step (w m d v : Vec n) (gap : ℚ) (h : Guard m v) :
    dot (localStep w m d gap) v = dot w v :=
  untouched _ _ _ _ (guarded_projection m v d h)

theorem universal_guard (w m v : Vec n) (hm : ∀ i, 0 ≤ m i) :
    (∀ d gap, 0 ≤ gap → dot (localStep w m d gap) v = dot w v) ↔ Guard m v := by
  constructor
  · intro always
    by_contra no
    have pos : 0 < room m v := lt_of_le_of_ne (room_nonneg _ _ hm) (by
      intro eq
      exact no ((blocked_iff _ _ hm).mp eq.symm))
    have eq := always v (room m v) pos.le
    rw [local_distance w m v _ hm pos.le,min_self] at eq
    linarith
  · exact fun h d gap _ => guarded_step w m d v gap h

def train (m w : Vec n) (xs : List (Vec n × ℚ)) :=
  xs.foldl (fun u x => localStep u m x.1 x.2) w

theorem guarded_stream (w m v : Vec n) (xs : List (Vec n × ℚ)) (h : Guard m v) :
    dot (train m w xs) v = dot w v := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    change dot (train m (localStep w m x.1 x.2) xs) v = _
    rw [ih, guarded_step _ _ _ _ _ h]

theorem guarded_mixture {k : ℕ} (w m v : Vec n) (courses : Fin k → List (Vec n × ℚ))
    (a : Fin k → ℚ) (unit : ∑ j, a j = 1) (h : Guard m v) :
    dot (fun i => ∑ j, a j * train m w (courses j) i) v = dot w v := by
  unfold dot
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  change (∑ j, a j * dot (train m w (courses j)) v) = _
  simp_rw [guarded_stream _ _ _ _ h]
  rw [← Finset.sum_mul, unit, one_mul]
  rfl

theorem two_stage_reading {k : ℕ} {I P A : Type}
    (u g : Vec k) (w m : Vec n) (xs : List (Vec k × ℚ)) (ys : List (Vec n × ℚ))
    (seen : I → Vec k) (roles : I → P → Vec n) (choose : (I → ℚ) → I)
    (decode : I → (P → ℚ) → A)
    (intentSafe : ∀ i, Guard g (seen i))
    (roleSafe : ∀ p, Guard m (roles (choose (fun i => dot u (seen i))) p)) :
    let c := choose (fun i => dot u (seen i))
    let c' := choose (fun i => dot (train g u xs) (seen i))
    decode c' (fun p => dot (train m w ys) (roles c' p)) =
    decode c (fun p => dot w (roles c p)) := by
  have f : (fun i => dot (train g u xs) (seen i)) =
      (fun i => dot u (seen i)) := funext fun i => guarded_stream _ _ _ _ (intentSafe i)
  rw [f]
  exact congrArg _ (funext fun p => guarded_stream _ _ _ _ (roleSafe p))

theorem competing_directions (w m d : Vec n) (gap : ℚ) (hg : 0 < gap)
    (hm : ∀ i, 0 ≤ m i) (hd : 0 < room m d) :
    dot (localStep w m d gap) (fun i => -d i) < dot w (fun i => -d i) := by
  have step := local_distance w m d gap hm hg.le
  have pos := lt_min hg hd
  have negation (a : Vec n) : dot a (fun i => -d i) = -dot a d := by
    simp [dot]
  rw [negation,negation]
  linarith

theorem unequal_old_effect :
    ∃ (w m d u v : Vec 2), (∀ i, 0 < m i) ∧
      dot (localStep w m d 1) d = dot (flatStep w m d 1) d ∧
      dot (localStep w m d 1) u < dot (flatStep w m d 1) u ∧
      dot (localStep w m d 1) v > dot (flatStep w m d 1) v := by
  refine ⟨fun _ => 0, fun i => if i.val = 0 then 1/3 else 1, fun _ => 1,
    fun i => if i.val = 0 then 1 else 0, fun i => if i.val = 0 then 0 else 1, ?_⟩
  constructor
  · intro i
    by_cases h : i.val = 0 <;> norm_num [h]
  · norm_num [dot,localStep,flatStep,change,room,energy,rate,direction,Fin.sum_univ_two,min_def]

theorem changed_input_counterexample :
    ∃ (w m d u v : Vec 2), Guard m u ∧ dot w u = dot w v ∧
      dot (localStep w m d 1) u = dot w u ∧ dot (localStep w m d 1) v ≠ dot w v := by
  refine ⟨fun _ => 0, fun i => if i.val = 0 then 0 else 1, fun _ => 1,
    fun i => if i.val = 0 then 1 else 0, fun _ => 1, ?_⟩
  constructor
  · intro i
    by_cases h : i.val = 0 <;> simp [h]
  · norm_num [dot,localStep,change,room,rate,direction,Fin.sum_univ_two,min_def]

end Research.ContinualReader
