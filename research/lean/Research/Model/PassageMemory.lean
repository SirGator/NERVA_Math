import Research.Model.FastMemory

/-! Selection of a contiguous answer by subthreshold leaky integration.
The currents and the common nonnegative retention factor are rational.
The proof compares complete lists of candidate scores with a two-score
streaming implementation. A singleton bonus is applied only on closure. -/
namespace Research.PassageMemory

structure Pulse where
  start : ℚ
  stop : ℚ
  inner : ℚ
  single : ℚ

structure Table where
  active : List ℚ
  closed : List ℚ

structure State where
  active : ℚ
  closed : ℚ

def one (p : Pulse) : ℚ := p.start + p.stop + p.single

def carry (r : ℚ) (p : Pulse) (v : ℚ) : ℚ := r * v + p.inner

def initial (p : Pulse) : State := ⟨p.start, one p⟩

def expand (p : Pulse) : Table := ⟨[p.start], [one p]⟩

/-- All starts remain open, and every possible end is recorded separately. -/
def enumerate (r : ℚ) (xs : Table) (p : Pulse) : Table :=
  let old := xs.active.map (carry r p)
  ⟨p.start :: old, xs.closed ++ (one p :: old.map (fun v => v + p.stop))⟩

/-- Compete before discarding the previous start, including when a single word
has a negative bonus. No bonus flows back to the surviving cell. -/
def step (r : ℚ) (s : State) (p : Pulse) : State :=
  let old := carry r p s.active
  ⟨max p.start old, max s.closed (max (one p) (old + p.stop))⟩

def Top (v : ℚ) (xs : List ℚ) : Prop := v ∈ xs ∧ ∀ w ∈ xs, w ≤ v

def Exact (s : State) (xs : Table) : Prop :=
  Top s.active xs.active ∧ Top s.closed xs.closed

theorem top_map {v : ℚ} {xs : List ℚ} (best : Top v xs)
    {f : ℚ → ℚ} (mono : Monotone f) : Top (f v) (xs.map f) := by
  constructor
  · exact List.mem_map.mpr ⟨v,best.1,rfl⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact mono (best.2 x hx)

theorem top_cons {v : ℚ} {xs : List ℚ} (x : ℚ) (best : Top v xs) :
    Top (max x v) (x :: xs) := by
  constructor
  · rcases le_total x v with h | h
    · rw [max_eq_right h]
      exact List.mem_cons_of_mem _ best.1
    · rw [max_eq_left h]
      exact List.mem_cons_self
  · intro y hy
    rcases List.mem_cons.mp hy with e | e
    · exact e.le.trans (le_max_left _ _)
    · exact (best.2 y e).trans (le_max_right _ _)

theorem top_append {u v : ℚ} {xs ys : List ℚ} (a : Top u xs) (b : Top v ys) :
    Top (max u v) (xs ++ ys) := by
  constructor
  · apply List.mem_append.mpr
    rcases le_total u v with h | h
    · rw [max_eq_right h]
      exact .inr b.1
    · rw [max_eq_left h]
      exact .inl a.1
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact (a.2 y h).trans (le_max_left _ _)
    · exact (b.2 y h).trans (le_max_right _ _)

theorem preserve_step {r : ℚ} (nonneg : 0 ≤ r) {s : State} {xs : Table}
    (exact : Exact s xs) (p : Pulse) : Exact (step r s p) (enumerate r xs p) := by
  have move : Monotone (carry r p) := by
    intro x y le
    exact add_le_add_left (mul_le_mul_of_nonneg_left le nonneg) _
  have active := top_map exact.1 move
  have close : Monotone (fun v : ℚ => v + p.stop) := by
    intro x y le
    exact add_le_add_left le _
  exact ⟨top_cons p.start active,top_append exact.2 (top_cons (one p) (top_map active close))⟩

theorem preserve_run {r : ℚ} (nonneg : 0 ≤ r) (more : List Pulse)
    {s : State} {xs : Table} (invariant : Exact s xs) :
    Exact (more.foldl (step r) s) (more.foldl (enumerate r) xs) := by
  induction more generalizing s xs with
  | nil => exact invariant
  | cons p tail ih => exact ih (preserve_step nonneg invariant p)

theorem streaming_exact {r : ℚ} (nonneg : 0 ≤ r) (head : Pulse) (tail : List Pulse) :
    Exact (tail.foldl (step r) (initial head)) (tail.foldl (enumerate r) (expand head)) := by
  apply preserve_run nonneg
  simp [Exact, Top, initial, expand]

theorem candidate_counts (r : ℚ) (xs : Table) (p : Pulse) :
    (enumerate r xs p).active.length = xs.active.length + 1 ∧
    (enumerate r xs p).closed.length = xs.closed.length + (xs.active.length + 1) := by
  simp [enumerate]

theorem negative_decay_reverses (r : ℚ) (neg : r < 0) (p : Pulse) :
    (0:ℚ) < 1 ∧ carry r p 1 < carry r p 0 := by
  unfold carry
  constructor <;> linarith

theorem singleton_leak :
    let a : Pulse := ⟨1,0,0,20⟩
    let b : Pulse := ⟨0,3,1,0⟩
    (step 1 (initial a) b).closed = 21 ∧ carry 1 b (one a) + b.stop = 25 := by
  norm_num [step,initial,carry,one,max_def]


/-- Two lists have the same counts up to two, at every nondecreasing binary test.
This retains multiplicity, including ties at the winning score. -/
def TopTwo (xs ys : List ℚ) : Prop :=
  ∀ test : ℚ → Bool, (∀ a b, a ≤ b → test a = true → test b = true) →
    min 2 (xs.countP test) = min 2 (ys.countP test)

theorem keep_two (a b : ℚ) (rest : List ℚ)
    (leaders : ∀ x ∈ rest, x ≤ a ∧ x ≤ b) :
    TopTwo (a :: b :: rest) [a,b] := by
  intro test monotone
  by_cases some : ∃ x ∈ rest, test x = true
  · obtain ⟨x,hx,h⟩ := some
    have ha := monotone x a (leaders x hx).1 h
    have hb := monotone x b (leaders x hx).2 h
    simp [ha,hb]
  · have zero : rest.countP test = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx h
      exact some ⟨x,hx,h⟩
    simp [List.countP_cons,zero]

theorem two_map {xs ys : List ℚ} (same : TopTwo xs ys)
    {f : ℚ → ℚ} (mono : Monotone f) :
    TopTwo (xs.map f) (ys.map f) := by
  intro test h
  simp only [List.countP_map]
  exact same (test ∘ f) (fun a b le => h _ _ (mono le))

theorem two_append {xs ys us vs : List ℚ} (a : TopTwo xs ys) (b : TopTwo us vs) :
    TopTwo (xs ++ us) (ys ++ vs) := by
  intro test h
  have ha := a test h
  have hb := b test h
  simp only [List.countP_append]
  omega

theorem two_step {x y : Table} {r : ℚ} (pos : 0 ≤ r)
    (active : TopTwo x.active y.active) (closed : TopTwo x.closed y.closed)
    (p : Pulse) :
    TopTwo (enumerate r x p).active (enumerate r y p).active ∧
    TopTwo (enumerate r x p).closed (enumerate r y p).closed := by
  have monotone : Monotone (carry r p) := by
    intro a b h
    exact add_le_add_left (mul_le_mul_of_nonneg_left h pos) _
  have move := two_map active monotone
  have singleton (v : ℚ) : TopTwo [v] [v] := by intro test h; rfl
  have finish : Monotone (fun v : ℚ => v + p.stop) := by
    intro a b h
    exact add_le_add_left h _
  exact ⟨two_append (singleton p.start) move,
    two_append closed (two_append (singleton (one p)) (two_map move finish))⟩

/-- Only conditional: a numerical error bound must be supplied separately. -/
theorem margin_preserves {a b a' b' e : ℚ} (gap : 2*e < a-b)
    (left : a-e ≤ a') (right : b' ≤ b+e) : b' < a' := by
  linarith

end Research.PassageMemory
