import Research.Model.SupportMemory

/-!
Learning from end answers, the benefit of question-dependent selection,
and identifying signed operands by one controlled intervention. The last
claim is conditional on a fixed affine path with coefficients in {-1,0,1}.
-/
namespace Research.QuantityMemory

open Finset
variable {I : Type}

section Competition
/-- Multiplicities include the question and all reused operand cues. -/
def score (s : Finset I) (w x : I → ℚ) := ∑ i ∈ s, w i * x i

def move (w d : I → ℚ) (t : ℚ) (i : I) := w i + t * d i

theorem shift (s : Finset I) (w d x : I → ℚ) (t : ℚ) :
    score s (move w d t) x = score s w x + t * score s d x := by
  simp only [score, move, add_mul, mul_assoc, sum_add_distrib, mul_sum]

theorem contrast (s : Finset I) (w a b : I → ℚ) :
    score s w a - score s w b = score s w (a - b) := by
  simp only [score, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem cancellation (w a b : I → ℚ) (t : ℚ) (i : I) (h : a i = b i) :
    move w (a - b) t i = w i := by simp [move, h]

theorem positive_norm (s : Finset I) (d : I → ℚ) {i : I} (hi : i ∈ s) (h : d i ≠ 0) :
    0 < score s d d := by
  exact sum_pos' (fun j _ => mul_self_nonneg (d j)) ⟨i, hi, mul_self_pos.mpr h⟩

theorem margin_step (s : Finset I) (w d : I → ℚ) (h : 0 < score s d d) :
    score s (move w d ((1 - score s w d) / score s d d)) d = 1 := by
  rw [shift, div_mul_cancel₀ _ h.ne']
  ring

theorem clipping (s : Finset I) (w d : I → ℚ)
    (h : score s d d < 1 - score s w d) : score s (move w d 1) d < 1 := by
  rw [shift, one_mul]
  linarith

theorem preserve (s : Finset I) (w d x : I → ℚ) {t : ℚ} (ht : t ≠ 0) :
    score s (move w d t) x = score s w x ↔ score s d x = 0 := by
  rw [shift, add_eq_left, mul_eq_zero]
  simp [ht]

theorem competitor (s : Finset I) (w d a b : I → ℚ) (t : ℚ) :
    score s (move w d t) b < score s (move w d t) a ↔
      -score s w (a - b) < t * score s d (a - b) := by
  rw [← sub_pos, contrast, shift]
  constructor <;> intro h <;> linarith

/-- Distinct paths with identical features remain tied under any contact update. -/
theorem tied_paths (s : Finset I) (w a b : I → ℚ) (h : ∀ i ∈ s, a i = b i) :
    score s w a = score s w b := by
  exact sum_congr rfl fun i hi => by rw [h i hi]

end Competition

section Choice
/-- The two proposed answers are fixed per question. A shared switch
    must use one branch on the whole group. -/
def shared (both readOnly numericOnly : ℕ) :=
  max (both + readOnly) (both + numericOnly)

def flexible (both readOnly numericOnly : ℕ) := both + readOnly + numericOnly

theorem shared_bound (b r n : ℕ) (pick : Bool) :
    b + (if pick then n else r) ≤ shared b r n := by
  unfold shared
  cases pick <;> simp

theorem shared_attained (b r n : ℕ) :
    b + (if r ≤ n then n else r) = shared b r n := by
  unfold shared
  split <;> omega

theorem switch_value (b r n : ℕ) :
    shared b r n + min r n = flexible b r n := by unfold shared flexible; omega

theorem strict_switch (b r n : ℕ) :
    shared b r n < flexible b r n ↔ 0 < r ∧ 0 < n := by unfold shared flexible; omega

theorem group_gain (s : Finset I) (b r n : I → ℕ) :
    (∑ i ∈ s, shared (b i) (r i) (n i)) + (∑ i ∈ s, min (r i) (n i)) =
    ∑ i ∈ s, flexible (b i) (r i) (n i) := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => switch_value _ _ _

theorem paying_for_errors (b r n mistakes actual : ℕ)
    (h : actual + mistakes = flexible b r n) :
    shared b r n < actual ↔ mistakes < min r n := by
  have := switch_value b r n
  omega

theorem merge_cost (r n u v : ℕ) : min r n + min u v ≤ min (r + u) (n + v) := by omega

theorem opposing_groups (r n u v : ℕ) :
    min r n + min u v < min (r + u) (n + v) ↔
      (r < n ∧ v < u) ∨ (n < r ∧ u < v) := by omega

end Choice

section Identify
/-- Linear combination of mentions and an arbitrary offset. Every theorem
    identifying operands assumes matching lengths. -/
def dot : List ℤ → List ℤ → ℤ
  | a :: as, x :: xs => a * x + dot as xs
  | _, _ => 0

def expr (c : ℤ) (a x : List ℤ) := c + dot a x

def code : List ℤ → ℤ
  | [] => 0
  | a :: as => a + 3 * code as

def edit (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (x + k) :: edit (3 * k) xs

def bounded (as : List ℤ) : Prop := ∀ a ∈ as, -1 ≤ a ∧ a ≤ 1

theorem edit_length (x : List ℤ) (k : ℤ) : (edit k x).length = x.length := by
  induction x generalizing k <;> simp_all [edit]

theorem edit_effect (a x : List ℤ) (h : a.length = x.length) (k : ℤ) :
    dot a (edit k x) = dot a x + k * code a := by
  induction a generalizing x k with
  | nil => simp [dot, code]
  | cons y ys ih =>
    cases x with
    | nil => simp at h
    | cons z zs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [edit, dot, dot, code, ih zs h]
      ring

theorem observed_change (c k : ℤ) (a x : List ℤ) (h : a.length = x.length) :
    expr c a (edit k x) - expr c a x = k * code a := by
  rw [expr, expr, edit_effect a x h]
  ring

theorem digit_unique (a b u v : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (h : a + 3*u = b + 3*v) : a = b ∧ u = v := by omega

theorem code_injective (a b : List ℤ) (n : a.length = b.length)
    (ha : bounded a) (hb : bounded b) (h : code a = code b) : a = b := by
  induction a generalizing b with
  | nil => simpa using n.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at n
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at n
      simp only [code] at h
      obtain ⟨rfl, e⟩ := digit_unique _ _ _ _ (ha x (by simp)) (hb y (by simp)) h
      exact congrArg (List.cons x) (ih ys n
        (fun z hz => ha z (List.mem_cons_of_mem _ hz))
        (fun z hz => hb z (List.mem_cons_of_mem _ hz)) e)

theorem operands_iff (c d k : ℤ) (hk : k ≠ 0) (a b x : List ℤ)
    (na : a.length = x.length) (nb : b.length = x.length) (ha : bounded a) (hb : bounded b) :
    expr c a (edit k x) - expr c a x = expr d b (edit k x) - expr d b x ↔ a = b := by
  rw [observed_change c k a x na, observed_change d k b x nb]
  constructor
  · intro h
    exact code_injective a b (na.trans nb.symm) ha hb (mul_left_cancel₀ hk h)
  · rintro rfl
    rfl

theorem identify (c d k : ℤ) (hk : k ≠ 0) (a b x : List ℤ)
    (na : a.length = x.length) (nb : b.length = x.length) (ha : bounded a) (hb : bounded b)
    (h : expr c a x = expr d b x) (e : expr c a (edit k x) = expr d b (edit k x)) :
    c = d ∧ a = b := by
  have ab := (operands_iff c d k hk a b x na nb ha hb).mp (by rw [e, h])
  subst b
  exact ⟨add_right_cancel h, rfl⟩

theorem transfer (c d k : ℤ) (hk : k ≠ 0) (a b x : List ℤ)
    (na : a.length = x.length) (nb : b.length = x.length) (ha : bounded a) (hb : bounded b)
    (h : expr c a x = expr d b x) (e : expr c a (edit k x) = expr d b (edit k x)) :
    ∀ z, expr c a z = expr d b z := by
  obtain ⟨rfl,rfl⟩ := identify c d k hk a b x na nb ha hb h e
  intro z
  rfl

theorem zero_response (a : List ℤ) (h : bounded a) (e : code a = 0) :
    ∀ v ∈ a, v = 0 := by
  induction a with
  | nil => simp
  | cons b bs ih =>
    rw [code] at e
    obtain ⟨hb,he⟩ := digit_unique b 0 (code bs) 0 (h b (by simp)) (by decide) e
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hb
    · exact ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) he v hv

theorem two_mentions (a b : ℤ) : code [a,b] = a + 3*b := by simp [code]

theorem difference_probe (x y k : ℤ) (h : y ≤ x) (e : y + 3*k ≤ x + k) :
    |(x + k) - (y + 3*k)| - |x - y| = -2*k := by
  rw [abs_of_nonneg (sub_nonneg.mpr e), abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem sum_probe (x y k : ℤ) :
    (x + k) + (y + 3*k) - (x+y) = 4*k := by ring

theorem binary_collision :
    dot [1,0] [1,2] = dot [-1,1] [1,2] ∧ ([1,0] : List ℤ) ≠ [-1,1] := by decide

theorem unbounded_collision :
    code [2,0] = code [-1,1] ∧ ([2,0] : List ℤ) ≠ [-1,1] := by decide

theorem single_observation :
    expr 0 [1,1] [2,3] = expr 5 [0,0] [2,3] ∧
    expr 0 [1,1] [3,6] ≠ expr 5 [0,0] [3,6] := by decide

theorem changing_path :
    expr 0 [1,1] [2,3] = expr 5 [0,0] [2,3] ∧
    expr 0 [1,1] [3,6] = expr 9 [0,0] [3,6] ∧
    expr 0 [1,1] [4,9] ≠ expr 9 [0,0] [4,9] := by decide

end Identify
end Research.QuantityMemory
