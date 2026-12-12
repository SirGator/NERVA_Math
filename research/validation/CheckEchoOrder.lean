import Std

/-! E8c. The cues name complete demonstrations in the external protocol.
The state contains everything needed for a deterministic transition, including
any pending feedback and random generator state. Each comparison starts from
one common checkpoint with the same two transition functions. Whether the
recorded runs satisfy these hypotheses requires a separate audit.
-/
namespace Research.EchoOrder

inductive Cue | x | xx deriving DecidableEq
inductive Key | a | d deriving DecidableEq

def other : Cue → Cue | .x => .xx | .xx => .x
def taught : Cue → Key | .x => .a | .xx => .d

/-- Zero-based block index, as in the schedule generator. -/
def plan (n : Nat) (first : Cue) : List Cue :=
  (List.range 12).map fun i => if i / n % 2 = 0 then first else other first

def orders : List (List Cue) :=
  [1, 2, 3, 6].flatMap fun n => [plan n .x, plan n .xx]

theorem design : orders.length = 8 ∧ orders.Nodup ∧
    ∀ l ∈ orders, l.length = 12 ∧ l.count .x = 6 ∧ l.count .xx = 6 ∧
      (l.map taught).count .a = 6 ∧ (l.map taught).count .d = 6 := by decide

theorem same_dose {a b : List Cue} (ha : a ∈ orders) (hb : b ∈ orders) :
    a.Perm b := by
  obtain ⟨_, ax, axx, _⟩ := design.2.2 a ha
  obtain ⟨_, bx, bxx, _⟩ := design.2.2 b hb
  apply List.perm_iff_count.mpr
  intro c
  cases c
  · exact ax.trans bx.symm
  · exact axx.trans bxx.symm

variable {State Result : Type}

/-- Necessity quantifies over all start states and all permutations of all
lengths. The two orders of just one pair already force commutation. -/
theorem order_independent_iff (step : State → Cue → State) :
    (∀ (s : State) (a b : List Cue), a.Perm b → a.foldl step s = b.foldl step s) ↔
    (∀ s, step (step s .x) .xx = step (step s .xx) .x) := by
  constructor
  · intro h s
    exact h s [.x, .xx] [.xx, .x] (.swap ..)
  · intro commute s a b p
    apply p.foldl_eq' _ s
    intro u _ v _ z
    cases u <;> cases v
    · rfl
    · exact commute z
    · exact (commute z).symm
    · rfl

/-- A common deterministic test can include further practice before reading. -/
theorem same_result (step : State → Cue → State) (read : State → Result)
    (commute : ∀ s, step (step s .x) .xx = step (step s .xx) .x)
    (s : State) {a b : List Cue} (ha : a ∈ orders) (hb : b ∈ orders) :
    read (a.foldl step s) = read (b.foldl step s) :=
  congrArg read ((order_independent_iff step).mpr commute s a b (same_dose ha hb))

/-- A changing result along a permutation has a witness among adjacent swaps. -/
private theorem swap_witness {a b : List Cue} (p : a.Perm b)
    (f : List Cue → Result) (diff : f a ≠ f b) :
    ∃ pre post u v, (pre ++ u :: v :: post).Perm a ∧
      f (pre ++ u :: v :: post) ≠ f (pre ++ v :: u :: post) := by
  induction p generalizing f with
  | nil => exact False.elim (diff rfl)
  | cons c _ ih =>
    obtain ⟨pre, post, u, v, h, hne⟩ := ih (fun l => f (c :: l)) diff
    exact ⟨c :: pre, post, u, v, h.cons c, hne⟩
  | swap u v l => exact ⟨[], l, v, u, .rfl, diff⟩
  | @trans a b c ab _ ih₁ ih₂ =>
    by_cases h : f a = f b
    · obtain ⟨pre, post, u, v, hp, hn⟩ := ih₂ f (h ▸ diff)
      exact ⟨pre, post, u, v, hp.trans ab.symm, hn⟩
    · exact ih₁ f h

/-- A different blind result implies failure to commute at a reachable
state. The witness has the same dose but may lie outside the eight orders. -/
theorem different_result (step : State → Cue → State) (read : State → Result)
    (s : State) {a b : List Cue} (ha : a ∈ orders) (hb : b ∈ orders)
    (diff : read (a.foldl step s) ≠ read (b.foldl step s)) :
    ∃ pre post u v, (pre ++ u :: v :: post).Perm a ∧
      pre.length + post.length = 10 ∧ u ≠ v ∧
      let z := pre.foldl step s
      step (step z u) v ≠ step (step z v) u ∧
      read (post.foldl step (step (step z u) v)) ≠
        read (post.foldl step (step (step z v) u)) := by
  obtain ⟨pre, post, u, v, hp, hn⟩ :=
    swap_witness (same_dose ha hb) (fun l => read (l.foldl step s)) diff
  have len := hp.length_eq.trans (design.2.2 a ha).1
  simp only [List.length_append, List.length_cons] at len
  simp only [List.foldl_append, List.foldl_cons] at hn
  exact ⟨pre, post, u, v, hp, by omega, by rintro rfl; exact hn rfl,
    fun eq => hn (congrArg (fun z => read (post.foldl step z)) eq), hn⟩

/- Counterexample for the converse. A deterministic recorder keeps the
whole history. Its blind readout only tests which cues have occurred. -/
def remember (s : List Cue) (c : Cue) := c :: s

def blind (s : List Cue) : Option Key × Option Key :=
  (if Cue.x ∈ s then some .a else none, if Cue.xx ∈ s then some .d else none)

theorem identical_answers_distinct_states :
    let states := orders.map fun l => l.foldl remember []
    states.length = 8 ∧ states.Nodup ∧ blind [] = (none, none) ∧
      ∀ s ∈ states, blind s = (some .a, some .d) := by decide

/- Even *identical states* on all eight orders do not establish invariance
over every balanced schedule. None starts with the three cues x, xx, xx. -/
inductive Scan | start | one | two | accept | reject deriving DecidableEq

def scan : Scan → Cue → Scan
  | .start, .x => .one
  | .one, .xx => .two
  | .two, .xx | .accept, _ => .accept
  | _, _ => .reject

theorem eight_are_not_exhaustive :
    (∀ l ∈ orders, l.foldl scan .start = .reject) ∧
      ∃ l : List Cue, l.Perm (plan 1 .x) ∧ l.foldl scan .start = .accept := by
  refine ⟨by decide, [.x, .xx, .xx, .x, .x, .xx, .x, .xx, .x, .xx, .x, .xx], ?_, by decide⟩
  exact List.perm_iff_count.mpr fun c => by cases c <;> decide

end Research.EchoOrder
