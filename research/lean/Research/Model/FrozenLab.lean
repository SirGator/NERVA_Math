-- Export of the frozen lab sessions. No proofs or world implementation.
-- SHA-256 of the manifest 26f4aa2a118affb664ca831eb9868efa1a78e5cae7cfea4eada9188e7cb58807
namespace Research.FrozenLab

def grid (x y : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) 0 (fun _ state => (state + y)) x)

def steps (x y : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) 0 (fun item state => (state + (item + y))) x)

def ruler (values : List Int) : Option Int :=
  match values with
  | [] => none
  | first :: _ => some (values.foldl (fun state item => (if state < item then item else state)) first)

def inverted (values : List Int) : Option Int :=
  match values with
  | [] => none
  | first :: _ => some (values.foldl (fun state item => (if state < item then state else item)) first)

def stacks (groups : List (Nat × Nat × Nat)) : Option Int :=
  ruler (groups.map fun p => Int.ofNat (grid p.2.2 (steps p.1 p.2.1)))

def clauses : Prop := ∀ A B C : Prop,
  (((A → C) ∧ (C → B)) → (A → B)) ∧
  (((A → B) ∧ (B → C)) → (A → C)) ∧
  (((B → C) ∧ (C → A)) → (B → A)) ∧
  (((A → C) ∧ (B → A)) → (B → C)) ∧
  (((B → A) ∧ (C → B)) → (C → A)) ∧
  (((A → B) ∧ (C → A)) → (C → B))

def identities : Prop := ∀ x y : Nat,
  steps x y = ((grid x y) + (steps x 0)) ∧
  steps x y = ((grid y x) + (steps x 0)) ∧
  steps x y = ((steps x 0) + (grid x y)) ∧
  steps x y = ((steps x 0) + (grid y x)) ∧
  steps x y = (steps x (grid y 1)) ∧
  steps x y = (steps x (grid 1 y)) ∧
  steps x y = (steps (x + 0) (grid y 1)) ∧
  steps x y = (steps (x + 0) (grid 1 y)) ∧
  steps x y = (steps (0 + x) (grid y 1)) ∧
  steps x y = (steps (0 + x) (grid 1 y)) ∧
  steps x y = (steps (grid x 1) y) ∧
  steps x y = (steps (grid x 1) (y + 0)) ∧
  steps x y = (steps (grid x 1) (0 + y)) ∧
  steps x y = (steps (grid x 1) (grid y 1)) ∧
  steps x y = (steps (grid x 1) (grid 1 y)) ∧
  steps x y = (steps (grid x 1) (steps 1 y)) ∧
  steps x y = (steps (grid 1 x) y) ∧
  steps x y = (steps (grid 1 x) (y + 0)) ∧
  steps x y = (steps (grid 1 x) (0 + y)) ∧
  steps x y = (steps (grid 1 x) (grid y 1)) ∧
  steps x y = (steps (grid 1 x) (grid 1 y)) ∧
  steps x y = (steps (grid 1 x) (steps 1 y)) ∧
  steps x y = (steps (steps 1 x) (grid y 1)) ∧
  steps x y = (steps (steps 1 x) (grid 1 y))

end Research.FrozenLab
