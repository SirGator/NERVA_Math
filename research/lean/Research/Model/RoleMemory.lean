import Research.Cognitive.Metaplasticity
import Research.Model.Clarification

/-! A bounded two-context abstraction, an occupancy bound for many terms
and separate conditions for transferring word corrections. The examples
model observations, not the floating-point dynamics of a cell. -/
namespace Research.RoleMemory

section Observation

/-- False denotes a persistent contrast, true a change in both contexts.
Context false was seen first. The new response in context true is true. -/
def role (change context : Bool) : Bool := context || change

def observation (change context : Bool) : Bool × Bool := (context,role change context)

theorem identical_new (n : ℕ) :
    List.replicate n (observation false true) =
      List.replicate n (observation true true) := by rfl

theorem impossible (n : ℕ) (read : List (Bool × Bool) → Option Bool) :
    ¬ ∀ change, read (List.replicate n (observation change true)) =
      some (role change false) := by
  intro h
  have a := h false
  rw [identical_new] at a
  have b := h true
  rw [b] at a
  contradiction

theorem informative_iff (probe : Bool) :
    (∃ read : Bool × Bool → Bool, ∀ b, read (observation b probe) = role b false)
      ↔ probe = false := by
  constructor
  · intro h
    obtain ⟨read, a⟩ := h
    cases probe
    · rfl
    · have h₀ : read (true,true) = false := a false
      have h₁ : read (true,true) = true := a true
      simp [h₀] at h₁
  · rintro rfl
    exact ⟨Prod.snd, fun _ => rfl⟩

/-- Probabilities of predicting each of the two answers on the old use.
On the new use the predictor is credited with a correct answer in both worlds. -/
theorem balanced_ceiling (p q : ℚ) (mass : p + q ≤ 1) :
    (p + 1 + q + 1) / 4 ≤ 3 / 4 := by linarith

end Observation

inductive State
  | empty
  | broad (source value : Bool)
  | pending (source old proposal : Bool)
  | pair (left right : Bool)
  deriving DecidableEq

abbrev Input := Option (Bool × Bool)

def respond (s : State) (c : Bool) : Option Bool :=
  match s with
  | .empty => none
  | .broad _ u => some u
  | .pending a _ v => if c = a then none else some v
  | .pair l r => some (if c then r else l)

def used (s : State) : ℕ :=
  match s with
  | .empty => 0
  | .broad _ _ => 1
  | _ => 2

def teach (s : State) (c y : Bool) : State :=
  match s with
  | .empty => .broad c y
  | .broad a u =>
    if y = u then s else if c = a then .broad c y else .pending a u y
  | .pending a u v =>
    if c = a then
      if y = v then .broad c y
      else if a then .pair v y else .pair y v
    else if y = u then .broad a u else .pending a u y
  | .pair l r => if c then .pair l y else .pair y r

def step (s : State) : Input → State
  | none => s
  | some (c,y) => teach s c y

def peak (s : State) (c : Bool) : ℝ := if respond s c = some true then 1 else 0

abbrev net : System Input where
  State := State
  initial := .empty
  advance := step
  reading := fun _ => 0
  memory := fun s i => peak s (i != 0)
  respond := fun s o => peak s (o.getD (false,false)).1
  readout := fun s => peak s true

theorem latest (s : State) (c y : Bool) : respond (teach s c y) c = some y := by
  cases s <;> cases c <;> cases y <;> simp [teach,respond] <;> split_ifs <;> simp_all

theorem delay (s : State) (n : ℕ) : net.runFrom s (List.replicate n none) = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,System.runFrom_cons]
    exact ih

theorem same_source (a u v : Bool) : teach (.broad a u) a v = .broad a v := by
  cases a <;> cases u <;> cases v <;> rfl

theorem one_ambiguity :
    net.run [some (false,false),some (true,true)] = State.pending false false true := rfl

theorem no_confirmation (n : ℕ) :
    net.runFrom (.pending false false true) (List.replicate n (some (true,true))) =
      State.pending false false true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,System.runFrom_cons]
    exact ih

theorem recheck (b c : Bool) :
    respond (teach (.pending false false true) false b) c = some (role b c) := by
  cases b <;> cases c <;> rfl

theorem release (b : Bool) :
    used (teach (.pending false false true) false b) = if b then 1 else 2 := by
  cases b <;> rfl

theorem write_local (u v b : Bool) : teach (.pair u v) true b = .pair u b := rfl

def first : List Input := [some (false,true),some (true,false),some (false,true)]
def write (b : Bool) : Input := some (true,b)

theorem formed : net.run first = State.pair true false := rfl

theorem retained (past : List Input) (ok : ∀ o ∈ past, Evidence write none o) :
    ∃ b, net.run (first ++ past) = State.pair true b := by
  induction past using List.reverseRecOn with
  | nil => exact ⟨false, formed⟩
  | append_singleton xs x ih =>
    obtain ⟨b,hb⟩ := ih (fun o ho => ok o (by simp [ho]))
    rw [← List.append_assoc,System.run_append,System.runFrom_singleton,hb]
    rcases ok x (by simp) with rfl | ⟨c,rfl⟩
    · exact ⟨b,rfl⟩
    · exact ⟨c,rfl⟩

theorem revisable : G9 net 0 1 write none 1 1 := by
  refine ⟨zero_lt_one,by decide,by decide,first,rfl,?_⟩
  intro past ok
  obtain ⟨b,h⟩ := retained past ok
  constructor
  · rw [h]
    change (0:ℝ) + 1 ≤ 1
    norm_num
  intro y n
  dsimp only
  rw [System.run_append,delay,System.run_append,h]
  change if y then (0:ℝ)+1 ≤ peak (.pair true y) true else peak (.pair true y) true ≤ 0
  cases y <;> norm_num [peak,respond]

section Capacity

/-- Each item starts with a single contact group. Unchanged old uses
retain the provisional second slot. Global changes release it. -/
def extra (change : Bool) : ℕ := if change then 0 else 1

def kept : List Bool → ℕ
  | [] => 0
  | b :: rest => extra b + kept rest

def reserve : List Bool → ℕ
  | [] => 0
  | b :: rest => max 1 (extra b + reserve rest)

def fits (available : ℕ) : List Bool → Prop
  | [] => True
  | b :: rest => 1 ≤ available ∧ fits (available - extra b) rest

theorem fits_iff (xs : List Bool) (k : ℕ) : fits k xs ↔ reserve xs ≤ k := by
  induction xs generalizing k with
  | nil => simp [fits,reserve]
  | cons b xs ih =>
    rw [fits,reserve,max_le_iff,ih]
    cases b <;> simp only [extra] <;> split_ifs <;> omega

theorem occupancy (xs : List Bool) :
    kept xs ≤ reserve xs ∧ reserve xs ≤ kept xs + 1 := by
  induction xs with
  | nil => simp [kept,reserve]
  | cons b xs ih =>
    rw [kept,reserve]
    omega

theorem final_item (xs : List Bool) (b : Bool) :
    reserve (xs ++ [b]) = kept xs + 1 := by
  induction xs with
  | nil => cases b <;> rfl
  | cons c xs ih =>
    rw [List.cons_append,reserve,kept,ih]
    omega

theorem same_end_different_peak :
    kept [true,false] = kept [false,true] ∧ fits 1 [true,false] ∧
      ¬ fits 1 [false,true] := by
  simp [fits,kept,extra]

end Capacity

section Application

variable {X Y : Type} [DecidableEq X]

def patch (base : X → Y) (key : X) (value : Y) (x : X) : Y :=
  if x = key then value else base x

theorem safe_elsewhere {I : Type} (base : X → Y) (key : I → X) (i j : I)
    (value : Y) (distinct : key i ≠ key j) :
    patch base (key i) value (key j) = base (key j) := by
  simp [patch, Ne.symm distinct]

theorem shared_damage {I : Type} (base : X → Y) (key : I → X) (i j : I)
    (value : Y) (shared : key i = key j) (old : base (key j) ≠ value) :
    patch base (key i) value (key j) ≠ base (key j) := by
  simpa [patch,shared] using Ne.symm old

end Application

section Frames

def hit (intent args : Bool) : ℚ := if intent && args then 1 else 0

theorem frame_ceiling (i a : Bool) : hit i a ≤ hit i true ∧ hit i a ≤ hit true a := by
  cases i <;> cases a <;> norm_num [hit]

theorem correction_needs_intent (i a b : Bool) :
    hit i a < hit i b ↔ i = true ∧ a = false ∧ b = true := by
  cases i <;> cases a <;> cases b <;> norm_num [hit]

/-- Joint selection maximizes a convex combination. Agreement on an
optimum cannot make that option strictly worse than a competitor. -/
def mix (p a b : ℚ) : ℚ := (1-p)*a + p*b

theorem agreement (p a b c d : ℚ) (lo : 0 ≤ p) (hi : p ≤ 1) (ha : c ≤ a) (hb : d ≤ b) :
    mix p c d ≤ mix p a b := by
  exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hi))
    (mul_le_mul_of_nonneg_left hb lo)

theorem role_switch (p a b c d : ℚ) (firstWins : c < a) (secondLoses : b < d) :
    mix p c d < mix p a b ↔ p < (a-c) / (a-c+(d-b)) := by
  rw [lt_div_iff₀ (by linarith : 0 < a-c+(d-b))]
  unfold mix
  constructor <;> intro h <;> linarith

end Frames

end Research.RoleMemory
