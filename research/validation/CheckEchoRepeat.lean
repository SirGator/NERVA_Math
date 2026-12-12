import Std

/-! E9e. External schedule in NERVA_Modell/research/echo/{repeat,repeat_audit}.py.
An action list records the visible responses, including silence, in time
order. It can be arbitrary. The tutor uses the length of the remaining
budget but never the values of future replies. These symbols describe
the external control logic only. No neural decision or learning effect
is inferred. The separate 56 frozen probes never enter a teaching run.
-/
namespace Research.EchoRepeat

inductive Arm | R | N | P | Q deriving DecidableEq
inductive Cue | trailing | both | leading deriving DecidableEq
inductive Action | a | d | silent deriving DecidableEq
inductive Mark | p | q deriving DecidableEq
inductive Level | one | two | four | eight deriving DecidableEq
inductive Role | first | demo | retry deriving DecidableEq

def cue (group : Nat) : Cue :=
  match group % 4 with
  | 0 => .trailing  -- "x "
  | 2 => .leading   -- " x"
  | _ => .both      -- "xx"

def target : Cue → Action | .both => .d | _ => .a

def marker (arm : Arm) (c : Cue) (prev : Action) : Option Mark :=
  match arm with
  | .N => none
  | .Q => some (if prev = target c then .q else .p)
  | .P | .R => some (if prev = target c then .p else .q)

theorem cycle (n : Nat) :
    [cue (4*n), cue (4*n+1), cue (4*n+2), cue (4*n+3)] =
      [.trailing,.both,.leading,.both] := by
  unfold cue
  rw [show 4*n % 4 = 0 by omega, show (4*n+1) % 4 = 1 by omega,
      show (4*n+2) % 4 = 2 by omega, show (4*n+3) % 4 = 3 by omega]
  rfl

theorem codes (c : Cue) (prev : Action) :
    marker .N c prev = none ∧ marker .R c prev = marker .P c prev ∧
    marker .P c prev ≠ marker .Q c prev ∧
    (marker .P c prev = some .p ↔ prev = target c) ∧
    (marker .Q c prev = some .p ↔ prev ≠ target c) := by
  cases c <;> cases prev <;> decide

def dose : Level → Nat | .one => 1 | .two => 2 | .four => 4 | .eight => 8
def bump : Level → Level | .one => .two | .two => .four | _ => .eight
abbrev History := Cue → Level
def fresh : History := fun _ => .one

def revise (arm : Arm) (h : History) (c : Cue) (reply : Action) : History :=
  fun i => if i = c then
      if arm = .R ∨ reply = target c then .one else bump (h c)
    else h i

theorem level_rule (arm : Arm) (h : History) (c : Cue) (reply : Action) :
    dose (revise arm h c reply c) =
      (if arm = .R ∨ reply = target c then 1 else min 8 (2 * dose (h c))) ∧
    ∀ j, j ≠ c → revise arm h c reply j = h j := by
  constructor
  · have eq : dose (bump (h c)) = min 8 (2 * dose (h c)) := by cases h c <;> rfl
    by_cases ok : arm = .R ∨ reply = target c
    · simp [revise,ok,dose]
    · simp [revise,ok,eq]
  · intro j ne
    simp [revise,ne]

theorem independent_singles (arm : Arm) (h : History) (reply : Action) :
    target .trailing = target .leading ∧
    revise arm h .trailing reply .leading = h .leading ∧
    revise arm h .leading reply .trailing = h .trailing := by
  exact ⟨rfl, (level_rule arm h .trailing reply).2 _ (by decide),
    (level_rule arm h .leading reply).2 _ (by decide)⟩

/-- Left counts windows after a failed first response. One is reserved
for the retry. A final truncated block can have three examples. -/
def quota (arm : Arm) (level : Level) (left : Nat) :=
  min (if arm = .R then 1 else dose level) (left - 1)

theorem bounds (arm : Arm) (level : Level) {left : Nat} (h : 0 < left) :
    quota arm level left + 1 ≤ left ∧ quota arm level left ≤ 8 ∧
    (quota arm level left = 0 ↔ left = 1) ∧
    (arm = .R → 2 ≤ left → quota arm level left = 1) := by
  cases arm <;> cases level <;> simp [quota,dose] <;> omega

/-- The remaining count in an example phase excludes the current example.
Only the immediately preceding action is used to prepare a marker. -/
inductive Phase
  | first
  | demo (more : Nat) (previous : Action)
  | retry (previous : Action)
  deriving DecidableEq

def follow : Nat → Action → Phase
  | 0, p => .retry p
  | n+1, p => .demo n p

def required : Phase → Nat
  | .first => 0
  | .demo n _ => n + 2
  | .retry _ => 1

structure State where
  group : Nat
  history : History
  phase : Phase

def start : State := ⟨0,fresh,.first⟩

structure Window where
  cue : Cue
  role : Role
  feedback : Option Mark
  demo : Option Action
  deriving DecidableEq

def display (arm : Arm) (s : State) : Window :=
  let c := cue s.group
  match s.phase with
  | .first => ⟨c,.first,none,none⟩
  | .demo _ p => ⟨c,.demo,marker arm c p,some (target c)⟩
  | .retry p => ⟨c,.retry,marker arm c p,none⟩

def closeGroup (arm : Arm) (s : State) (reply : Action) : State :=
  ⟨s.group+1, revise arm s.history (cue s.group) reply, .first⟩

def advance (arm : Arm) (s : State) (left : Nat) (reply : Action) : State :=
  match s.phase with
  | .first =>
    if reply = target (cue s.group) then closeGroup arm s reply
    else if left = 0 then {s with group := s.group + 1}
    else {s with phase := follow (quota arm (s.history (cue s.group)) left) reply}
  | .demo n _ => {s with phase := follow n reply}
  | .retry _ => closeGroup arm s reply

theorem last_two (arm : Arm) (g : Nat) (h : History) (x : Action)
    (miss : x ≠ target (cue g)) :
    advance arm ⟨g,h,.first⟩ 0 x = ⟨g+1,h,.first⟩ ∧
    advance arm ⟨g,h,.first⟩ 1 x = ⟨g,h,.retry x⟩ := by
  simp [advance,miss,quota,follow]

def safe (w : Window) : Prop :=
  (w.role = .first → w.feedback = none) ∧
    w.demo = if w.role = .demo then some (target w.cue) else none

theorem presentation (arm : Arm) (s : State) : safe (display arm s) := by
  unfold display
  cases s.phase <;> simp [safe]

theorem room (arm : Arm) (s : State) (left : Nat) (x : Action)
    (h : required s.phase ≤ left+1) :
    required (advance arm s left x).phase ≤ left := by
  have count (n : Nat) : required (follow n x) = n+1 := by cases n <;> rfl
  cases s with
  | mk g history p =>
    cases p with
    | first =>
      by_cases good : x = target (cue g)
      · simp [advance,good,closeGroup,required]
      by_cases done : left = 0
      · simp [advance,good,done,required]
      simp only [advance,good,done,↓reduceIte,count]
      exact (bounds arm (history (cue g)) (by omega : 0 < left)).1
    | demo n p =>
      simp only [advance,count]
      simp [required] at h
      omega
    | retry p => simp [advance,closeGroup,required]

def run (arm : Arm) (s : State) : List Action → List Window × State
  | [] => ([],s)
  | x :: xs =>
    let out := run arm (advance arm s xs.length x) xs
    (display arm s :: out.1, out.2)

/-- The invariant covers all possible replies, including silence and
responses that disagree with a displayed demonstration. -/
theorem budget (arm : Arm) (xs : List Action) (s : State)
    (fits : required s.phase ≤ xs.length) :
    (run arm s xs).1.length = xs.length ∧
    (∀ w ∈ (run arm s xs).1, safe w) ∧ (run arm s xs).2.phase = .first := by
  induction xs generalizing s with
  | nil =>
    cases s with
    | mk g h p => cases p <;> simp_all [run,required]
  | cons x xs ih =>
    obtain ⟨len,hw,endPhase⟩ := ih _ (room arm s xs.length x fits)
    simp only [run,List.length_cons,len,List.mem_cons,endPhase]
    refine ⟨True.intro,?_,True.intro⟩
    rintro w (rfl | member)
    · exact presentation arm s
    · exact hw _ member

theorem registered (arm : Arm) {xs : List Action} (h : xs.length = 48) :
    let out := run arm start xs
    out.1.length = 48 ∧ out.2.phase = .first ∧
    (∀ w ∈ out.1, (w.role = .first → w.feedback = none ∧ w.demo = none) ∧
      (w.role = .retry → w.demo = none)) ∧ out.1.length + 56 = 104 := by
  obtain ⟨len,hw,ended⟩ := budget arm xs start (by simp [start,required])
  refine ⟨len.trans h,ended,?_,by simp [len,h]⟩
  intro w mem
  obtain ⟨m,e⟩ := hw w mem
  constructor
  · intro first
    exact ⟨m first,by simpa [first] using e⟩
  · intro retry
    simpa [retry] using e

/-- The suffix after a failed first answer. Each example uses the newest
reply for its marker. With no example, the retry uses the first answer. -/
def suffix (arm : Arm) (c : Cue) (prev : Action) : List Action → List Window
  | [] => [⟨c,.retry,marker arm c prev,none⟩]
  | x :: xs => ⟨c,.demo,marker arm c prev,some (target c)⟩ :: suffix arm c x xs

theorem suffix_size (arm : Arm) (c : Cue) (prev : Action) (xs : List Action) :
    (suffix arm c prev xs).length = xs.length + 1 ∧
    (suffix arm c prev xs).countP (fun w => w.role == .demo) = xs.length := by
  induction xs generalizing prev with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨len,num⟩ := ih x
    simp [suffix,len,num]

/-- Demonstration replies can alter the markers but do not alter the
number of examples or the next level. The latter uses the retry alone. -/
theorem follow_block (arm : Arm) (g : Nat) (h : History) (prev : Action)
    (xs : List Action) (retry : Action) (rest : List Action) :
    let tail := run arm ⟨g+1,revise arm h (cue g) retry,.first⟩ rest
    run arm ⟨g,h,follow xs.length prev⟩ (xs ++ retry :: rest) =
      (suffix arm (cue g) prev xs ++ tail.1,tail.2) := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,show follow (xs.length+1) prev = .demo xs.length prev from rfl,
      List.cons_append,run,advance,display,suffix]
    rw [ih x]

/-- Exactly the reserved number of examples and one retry intervene
between the missed first attempt and the next group's first attempt. -/
theorem failed_first (arm : Arm) (g : Nat) (h : History) (x : Action)
    (miss : x ≠ target (cue g)) (xs : List Action) (retry : Action) (rest : List Action)
    (size : xs.length = quota arm (h (cue g)) (xs ++ retry :: rest).length) :
    let tail := run arm ⟨g+1,revise arm h (cue g) retry,.first⟩ rest
    run arm ⟨g,h,.first⟩ (x :: (xs ++ retry :: rest)) =
      (⟨cue g,.first,none,none⟩ :: (suffix arm (cue g) x xs ++ tail.1),tail.2) := by
  have room : (xs ++ retry :: rest).length ≠ 0 := by simp
  rw [run]
  simp only [advance,miss,room,↓reduceIte,← size]
  rw [follow_block]
  rfl

theorem first_success (arm : Arm) (g : Nat) (h : History) (left : Nat) :
    let s := advance arm ⟨g,h,.first⟩ left (target (cue g))
    s.group = g+1 ∧ s.phase = .first ∧ s.history (cue g) = .one := by
  simp [advance,closeGroup,revise]

/-- The same absence of a reply throughout a fixed budget produces very
different exposures. Values below are exact schedules on synthetic histories. -/
def profile (arm : Arm) (answers : List Action) :=
  let windows := (run arm start answers).1
  (windows.countP fun w => w.role == .first,
   windows.countP fun w => w.role == .demo,
   windows.countP fun w => w.role == .retry)

theorem silent_fixed :
    profile .R (List.replicate 48 .silent) = (16,16,16) := by decide +kernel

theorem silent_adaptive :
    ∀ a ∈ [Arm.P, .Q, .N], profile a (List.replicate 48 .silent) = (10,28,10) := by
  decide +kernel

theorem successful_firsts (arm : Arm) :
    profile arm ((List.range 48).map (fun n => target (cue n))) = (48,0,0) := by
  cases arm <;> decide +kernel

/-- Correct first responses to the two visits with a leading space
leave room for additional examples of a different cue. Continuous
failure therefore need not yield the most demonstrations. -/
def selective : List Action :=
  (List.range 48).map (fun i => if i = 6 ∨ i = 21 then .a else .silent)

theorem more_examples_with_success :
    profile .P selective = (10,30,8) := by decide +kernel

/-- A synthetic reply based only on help. Repeating the example or
responding to a remaining marker can both mimic independent success. -/
def assisted (w : Window) : Action :=
  match w.demo with
  | some actual => actual
  | none => if w.feedback = some .p then .a else .d

theorem retry_need_not_transfer :
    let rows := (run .P start [.d,.a,.a]).1
    rows.map assisted = [.d,.a,.a] ∧
    rows.map Window.role = [.first,.demo,.retry] ∧
    assisted ⟨.trailing,.retry,some .p,none⟩ = target .trailing ∧
    assisted ⟨.trailing,.first,none,none⟩ ≠ target .trailing := by decide

/-- A constant choice can agree with both positions of a single x or
with xx. It can never satisfy all three independent blind probes. -/
theorem blind_limit (reply : Action) :
    ¬ (reply = target .trailing ∧ reply = target .leading ∧ reply = target .both) := by
  cases reply <;> decide

end Research.EchoRepeat
