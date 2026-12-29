module

public import NERVA.Dynamics.ContextBinding

/-!
# Identifiability when an unfamiliar name has a known operation or a learned meaning

A row holds one literal question asked after two different learning histories.
The required answers differ. Neither greedy choice nor the scoring rule is
restricted to a binary output alphabet. An invalid answer can miss both targets.
-/

@[expose] public section

namespace NERVA.Dynamics.CounterfactualTransfer

open ContextBinding

variable {Y : Type*}

structure Trial (Y : Type*) where
  left : Y
  right : Y
  targetLeft : Y
  targetRight : Y
  different : targetLeft ≠ targetRight

variable [DecidableEq Y]

def points (q : Trial Y) : ℕ := hit q.left q.targetLeft + hit q.right q.targetRight

def paired (q : Trial Y) : ℕ :=
  if q.left = q.targetLeft ∧ q.right = q.targetRight then 1 else 0

def same (q : Trial Y) : ℕ := hit q.left q.right

theorem row (q : Trial Y) :
    2 * paired q ≤ points q ∧ points q ≤ 1 + paired q ∧ paired q + same q ≤ 1 := by
  by_cases a : q.left = q.targetLeft
  · by_cases b : q.right = q.targetRight
    · simp [points, paired, same, hit, a, b, q.different]
    · simp [points, paired, same, hit, a, b]
      split <;> decide
  · by_cases b : q.right = q.targetRight <;>
      simp [points, paired, same, hit, a, b] <;> split <;> decide

/-- Count a statistic over a list, preserving repeated presentations. -/
def total (f : Trial Y → ℕ) : List (Trial Y) → ℕ
  | [] => 0
  | q :: qs => f q + total f qs

/-- With h hits, p correct pairs and u unchanged responses among n questions,
2p ≤ h ≤ n+p, and p+u ≤ n. No independence assumption on the questions. -/
theorem counts (qs : List (Trial Y)) :
    2 * total paired qs ≤ total points qs ∧
    total points qs ≤ qs.length + total paired qs ∧
    total paired qs + total same qs ≤ qs.length := by
  induction qs with
  | nil => simp [total]
  | cons q qs ih =>
    have h := row q
    simp only [total, List.length_cons]
    omega

theorem unchanged (qs : List (Trial Y)) (h : total same qs = qs.length) :
    total points qs ≤ qs.length ∧ total paired qs = 0 := by
  have limits := counts qs
  omega

/-- Any information that cannot be observed by the learner cannot decide
between two different targets on the same future continuation. The argument
also holds with randomness fixed and included in the observed experience. -/
theorem unidentifiable {Experience State : Type*}
    (train : Experience → State) (continuation : State → Y)
    (x z : Experience) (h : x = z) (a b : Y) (ne : a ≠ b) :
    hit (continuation (train x)) a + hit (continuation (train z)) b ≤ 1 := by
  subst z
  exact hidden a b _ ne

omit [DecidableEq Y] in
/-- Each complete equality row separates its pre-query state from the state
of every other complete name. A single common suffix suffices as a witness. -/
theorem equality_separates {Name State : Type*}
    (state : Name → State) (ask : State → Name → Y)
    (yes no : Y) (ne : yes ≠ no) (solved : Name → Prop)
    (accept : ∀ a, solved a → ask (state a) a = yes)
    (reject : ∀ a b, solved a → a ≠ b → ask (state a) b = no)
    {a b : Name} (ha : solved a) (hb : solved b) (ab : a ≠ b) :
    state a ≠ state b := by
  intro eq
  have h := reject a b ha ab
  rw [eq, accept b hb] at h
  exact ne h

omit [DecidableEq Y] in
/-- Successful binding by either name with opposite labels rules out
a query encoding that discards order, for this fixed history. -/
theorem binding_separates {Letter State : Type*}
    (query : Letter × Letter → State) (answer : State → Y)
    (a b : Letter) (one two : Y) (ne : one ≠ two)
    (first : answer (query (a,b)) = one) (second : answer (query (b,a)) = two) :
    query (a,b) ≠ query (b,a) := by
  intro eq
  exact ne (first.symm.trans ((congrArg answer eq).trans second))

end NERVA.Dynamics.CounterfactualTransfer
