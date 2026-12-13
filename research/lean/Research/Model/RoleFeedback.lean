import Research.Model.RoleMemory

/-! A quantized two-candidate return relay, its response to iteration
and the optimal guard for finite evidence. All results concern the
specified score model. They do not assume calibrated probabilities. -/
namespace Research.RoleFeedback

/-- g is the gain of the feedback, h is the hold margin, a is
the initial advantage and b the new advantage of the second choice. -/
def fire (g h a b : ℤ) : Bool := decide (8*a+h < g*b)

theorem crossing (g h a b : ℤ) : fire g h a b = true ↔ 8*a+h < g*b := by
  simp [fire]

theorem tie (g h a b : ℤ) (eq : g*b = 8*a+h) : fire g h a b = false := by
  simp [fire,eq]

theorem silence (h a b : ℤ) (hh : 0 ≤ h) (ha : 0 ≤ a) : fire 0 h a b = false := by
  simp [fire]
  omega

theorem positive (g h a b : ℤ) (hg : 0 ≤ g) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (on : fire g h a b = true) : 0 < b := by
  have t := (crossing g h a b).mp on
  by_contra! h
  have := mul_nonpos_of_nonneg_of_nonpos hg h
  omega

theorem raise_gain (g g' h a b : ℤ) (hg : 0 ≤ g) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (on : fire g h a b = true) (larger : g ≤ g') : fire g' h a b = true := by
  have pos := positive g h a b hg hh ha on
  exact (crossing _ _ _ _).mpr (lt_of_lt_of_le ((crossing _ _ _ _).mp on)
    (mul_le_mul_of_nonneg_right larger pos.le))

theorem lower_hold (g h h' a b : ℤ) (on : fire g h a b = true) (lower : h' ≤ h) :
    fire g h' a b = true := by
  rw [crossing] at on ⊢
  omega

theorem minimum (g h a b c : ℤ) (hg : 0 ≤ g) :
    fire g h a (min b c) = (fire g h a b && fire g h a c) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,crossing,crossing,crossing]
  rcases le_total b c with bc | cb
  · rw [min_eq_left bc]
    exact ⟨fun p => ⟨p,lt_of_lt_of_le p (mul_le_mul_of_nonneg_left bc hg)⟩,And.left⟩
  · rw [min_eq_right cb]
    exact ⟨fun p => ⟨lt_of_lt_of_le p (mul_le_mul_of_nonneg_left cb hg),p⟩,And.right⟩

/-- In the range before clipping, half a tick of rounding in each
gap costs at most (g + 8)/2 ticks of net drive. -/
theorem round_error (g a b x y : ℚ) (hg : 0 ≤ g)
    (hx : |x-a| ≤ 1/2) (hy : |y-b| ≤ 1/2) :
    |(g*y-8*x)-(g*b-8*a)| ≤ (g+8)/2 := by
  rw [abs_le] at hx hy ⊢
  have p := mul_le_mul_of_nonneg_left hy.1 hg
  have q := mul_le_mul_of_nonneg_left hy.2 hg
  constructor <;> linarith

theorem robust_on (g h a b x y : ℚ) (hg : 0 ≤ g)
    (hx : |x-a| ≤ 1/2) (hy : |y-b| ≤ 1/2)
    (margin : 8*a+h+(g+8)/2 < g*b) : 8*x+h < g*y := by
  have bound := (abs_le.mp (round_error g a b x y hg hx hy)).1
  linarith

theorem robust_off (g h a b x y : ℚ) (hg : 0 ≤ g)
    (hx : |x-a| ≤ 1/2) (hy : |y-b| ≤ 1/2)
    (margin : g*b+(g+8)/2 ≤ 8*a+h) : g*y ≤ 8*x+h := by
  have bound := (abs_le.mp (round_error g a b x y hg hx hy)).2
  linarith

/-- x and y record what would fire when reading under each hypothesis. -/
def step (x y b : Bool) := if b then y else x

def loop (x y : Bool) : ℕ → Bool
  | 0 => false
  | n+1 => step x y (loop x y n)

theorem stationary (x y : Bool) : (∀ b, step x y b = b) ↔ x = false ∧ y = true := by
  cases x <;> cases y <;> simp [step,Bool.forall_bool]

theorem oscillation (x y : Bool) :
    (¬ ∃ b, step x y b = b) ↔ x = true ∧ y = false := by
  cases x <;> cases y <;> simp [step]

theorem alternates (n : ℕ) :
    loop true false (2*n) = false ∧ loop true false (2*n+1) = true := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ]
    change step true false (loop true false (2*n+1)) = false ∧
      step true false (step true false (loop true false (2*n+1))) = true
    rw [ih.2]
    exact ⟨rfl,rfl⟩

theorem stable_switch (x y : Bool) :
    (∀ n, loop x y (n+1) = true) ↔ (x && y) = true := by
  constructor
  · intro h
    have a : x = true := h 0
    have b : step x y x = true := h 1
    simp [step,a] at b
    simp [a,b]
  · intro h n
    rw [Bool.and_eq_true] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [loop,step]

theorem one_shot_risk :
    loop true false 1 = true ∧ loop true false 2 = false := ⟨rfl,rfl⟩

/-- A fixed gain reduces each pair to an integer advantage before
subtraction of the hold margin, and the correctness of each answer. -/
structure Trial where
  score : ℤ
  first : Bool
  second : Bool

def wins (t : Trial) : Prop := t.first = false ∧ t.second = true
def harms (t : Trial) : Prop := t.first = true ∧ t.second = false

def hit (h : ℤ) (t : Trial) : Bool := if h < t.score then t.second else t.first

theorem ceiling (t : Trial) (h : ℤ) : hit h t = true → (t.first || t.second) = true := by
  unfold hit
  split <;> intro ok <;> simp [ok]

theorem exact_at (t : Trial) (h : ℤ) :
    hit h t = (t.first || t.second) ↔
      (harms t → t.score ≤ h) ∧ (wins t → h < t.score) := by
  obtain ⟨s,a,b⟩ := t
  cases a <;> cases b <;> by_cases q : h < s <;> simp [hit,harms,wins,q]
  omega

/-- Only examples damaged by switching constrain the lower bound. -/
def protect : List Trial → ℤ
  | [] => 0
  | t :: ts => if t.first && !t.second then max t.score (protect ts) else protect ts

theorem protect_le (ts : List Trial) (h : ℤ) :
    protect ts ≤ h ↔ 0 ≤ h ∧ ∀ t ∈ ts, harms t → t.score ≤ h := by
  induction ts with
  | nil => simp [protect]
  | cons t ts ih =>
    rw [protect]
    by_cases q : harms t
    · have he : (t.first && !t.second) = true := by simp [q.1,q.2]
      simp only [he,ite_true,max_le_iff,ih,List.forall_mem_cons,q,true_implies]
      tauto
    · have he : (t.first && !t.second) = false := by
        cases a : t.first <;> cases b : t.second <;> simp_all [harms]
      simp only [he,Bool.false_eq_true,ite_false,ih,List.forall_mem_cons,q,false_implies,true_and]

def best (ts : List Trial) (h : ℤ) :=
  0 ≤ h ∧ ∀ t ∈ ts, hit h t = (t.first || t.second)

theorem best_iff (ts : List Trial) (h : ℤ) :
    best ts h ↔ protect ts ≤ h ∧ ∀ t ∈ ts, wins t → h < t.score := by
  rw [best,protect_le]
  simp only [exact_at]
  constructor
  · intro p
    exact ⟨⟨p.1,fun t m => (p.2 t m).1⟩,fun t m => (p.2 t m).2⟩
  · intro p
    exact ⟨p.1.1,fun t m => ⟨p.1.2 t m,p.2 t m⟩⟩

theorem separable (ts : List Trial) :
    (∃ h, best ts h) ↔ ∀ t ∈ ts, wins t → protect ts < t.score := by
  constructor
  · rintro ⟨h,hh⟩
    obtain ⟨a,b⟩ := (best_iff ts h).mp hh
    exact fun t m w => lt_of_le_of_lt a (b t m w)
  · intro p
    exact ⟨protect ts,(best_iff _ _).mpr ⟨le_rfl,p⟩⟩

theorem blocked (ts : List Trial) (a b : Trial) (ha : a ∈ ts) (hb : b ∈ ts)
    (loss : harms a) (gain : wins b) (bad : b.score ≤ a.score) : ¬ ∃ h, best ts h := by
  intro p
  have x := (separable ts).mp p b hb gain
  have y := ((protect_le ts (protect ts)).mp le_rfl).2 a ha loss
  omega

def count (ts : List Trial) (ok : Trial → Bool) : ℕ := (ts.filter ok).length

def won (h : ℤ) (t : Trial) : Bool := !t.first && hit h t
def lost (h : ℤ) (t : Trial) : Bool := t.first && !hit h t

theorem balance (ts : List Trial) (h : ℤ) :
    count ts (hit h) + count ts (lost h) = count ts Trial.first + count ts (won h) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold count at *
    simp only [List.filter_cons]
    cases a : t.first <;> cases b : hit h t <;>
      simp only [won,lost,a,b,Bool.not_true,Bool.not_false,Bool.and_true,Bool.and_false,
        Bool.false_eq_true,ite_false,ite_true,List.length_cons] <;> omega

theorem improves_iff (ts : List Trial) (h : ℤ) :
    count ts Trial.first < count ts (hit h) ↔ count ts (lost h) < count ts (won h) := by
  have := balance ts h
  omega

theorem zero_loss (ts : List Trial) : count ts (lost (protect ts)) = 0 := by
  have safe := ((protect_le ts (protect ts)).mp le_rfl).2
  suffices ts.filter (lost (protect ts)) = [] by simp [count,this]
  apply List.filter_eq_nil_iff.mpr
  intro t m
  by_cases a : t.first = true
  · by_cases b : t.second = true
    · simp [lost,hit,a,b]
    · have le := safe t m ⟨a,Bool.eq_false_iff.mpr b⟩
      simp [lost,hit,not_lt.mpr le]
  · simp [lost,a]

theorem first_never_suffices :
    ∃ t : Trial, wins t ∧ ∀ h : ℤ, 0 ≤ h → hit h t = false := by
  refine ⟨⟨0,false,true⟩,⟨rfl,rfl⟩,?_⟩
  intro h hh
  simp [hit,not_lt.mpr hh]

end Research.RoleFeedback
