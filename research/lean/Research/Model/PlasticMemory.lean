import Research.Model.FastMemory

/-! Local regulation after a bounded pair update. The proposal is the
already bounded new value, and the direction is its sign relative to
the current weight. These statements do not model binary rounding. -/
namespace Research.PlasticMemory

def advance (h d : ℤ) : ℤ := max (-3) (min 3 (h+d))

def direction (w p : ℚ) : ℤ :=
  if w < p then 1 else if p < w then -1 else 0

def gain (h d : ℤ) : ℚ := if h*d ≤ -2 then 1/4 else 1

def publish (h : ℤ) (w p : ℚ) : ℚ :=
  w + gain h (direction w p) * (p-w)

theorem bounded_history (h d : ℤ) :
    -3 ≤ advance h d ∧ advance h d ≤ 3 := by
  unfold advance
  omega

theorem quiet (h : ℤ) (w : ℚ) (lo : -3 ≤ h) (hi : h ≤ 3) :
    publish h w w = w ∧ advance h (direction w w) = h := by
  constructor
  · simp [publish]
  · simp only [direction, lt_self_iff_false, ite_false, advance]
    omega

/-- Local gating cannot carry a bounded proposal outside its interval. -/
theorem preserves_interval (h : ℤ) (lo hi w p : ℚ)
    (hw : lo ≤ w ∧ w ≤ hi) (hp : lo ≤ p ∧ p ≤ hi) :
    lo ≤ publish h w p ∧ publish h w p ≤ hi := by
  unfold publish gain
  split <;> constructor <;> linarith

def after (h d : ℤ) : ℕ → ℤ
  | 0 => h
  | n+1 => advance (after h d n) d

theorem full_after_two (h d : ℤ) (hd : d = 1 ∨ d = -1)
    (lo : -3 ≤ h) (hi : h ≤ 3) (n : ℕ) :
    gain (after h d (n+2)) d = 1 := by
  have inv : -3 ≤ after h d n ∧ after h d n ≤ 3 := by
    cases n with
    | zero => exact ⟨lo, hi⟩
    | succ k => exact bounded_history _ _
  change gain (advance (advance (after h d n) d) d) d = 1
  unfold gain
  rw [ite_eq_right]
  rcases hd with rfl | rfl <;> simp only [advance, mul_one, mul_neg] <;> omega

theorem tight_release :
    gain 3 (-1) = 1/4 ∧ gain (after 3 (-1) 1) (-1) = 1/4 ∧
    gain (after 3 (-1) 2) (-1) = 1 := by
  norm_num [gain, after, advance]

/-- The first two opposite proposals lose a quarter of their actual
size each. Their sizes can differ even under the same spike timing. -/
theorem protected_margin (w p q : ℚ) (hp : p < w) (hq : q < publish 3 w p) :
    publish (advance 3 (direction w p)) (publish 3 w p) q =
      w - ((w-p) + (publish 3 w p-q))/4 := by
  have d : direction w p = -1 := by simp [direction, hp, not_lt.mpr hp.le]
  have e : direction (publish 3 w p) q = -1 := by simp [direction, hq, not_lt.mpr hq.le]
  rw [d, publish, e]
  unfold publish
  rw [d]
  norm_num [gain, advance]
  ring

theorem first_two_preserve (w p q θ : ℚ) (hp : p < w) (hq : q < publish 3 w p)
    (room : (w-p) + (publish 3 w p-q) < 4*(w-θ)) :
    θ < publish (advance 3 (direction w p)) (publish 3 w p) q := by
  rw [protected_margin w p q hp hq]
  linarith

def sealed (h : ℤ) (w : ℚ) (changes : List ℚ) : ℚ :=
  changes.foldl (fun x p => if h = 3 ∨ h = -3 then x else p) w

theorem sealed_never_reverses (w : ℚ) (changes : List ℚ) (pos : 0 < w) :
    0 < sealed 3 w changes := by
  induction changes with
  | nil => exact pos
  | cons p rest ih => simpa [sealed] using ih

/-- Identical observed histories and a common deterministic readout
cannot distinguish a transient contradiction from a permanent switch. -/
theorem incompatible_targets {State : Type} (read : State → Bool)
    {noise change : State} (same : noise = change) (old : Bool) :
    ¬ (read noise = old ∧ read change = !old) := by
  rintro ⟨first, second⟩
  rw [← same, first] at second
  cases old <;> contradiction

def expanded (n : ℚ) : ℚ := n + n*(n-1)/2

/-- For equal size cues, adding all unordered pairs decreases the
fraction of shared active contacts whenever overlap is partial. -/
theorem overlap_fraction (r n : ℚ) (hr : 0 < r) (hn : r < n) :
    expanded r / expanded n < r / n := by
  have hn0 := hr.trans hn
  have hpos : 0 < expanded n := by
    unfold expanded
    nlinarith
  rw [div_lt_div_iff₀ hpos hn0]
  unfold expanded
  nlinarith [mul_pos (mul_pos hr hn0) (sub_pos.mpr hn)]

end Research.PlasticMemory
