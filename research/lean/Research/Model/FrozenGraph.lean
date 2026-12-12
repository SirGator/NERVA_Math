import Research.Model.FiniteLoop

-- Generated after freezing, in spike readout order. Manifest SHA-256
-- 11298a85bec0f5f70bbeb50d11eadf74bfc44456558a5b0d269787791b829b32
namespace Research.FrozenGraph

abbrev Links (α : Type) := Set (α × α)
variable {α : Type}

def project (a : Links α) (s : Set α) : Set α := {y | ∃ x ∈ s, (x, y) ∈ a}
def converse (a : Links α) : Links α := {p | (p.2, p.1) ∈ a}

def clause0 (a b : Links α) : Links α :=
  {p | ∃ m, (p.1, m) ∈ a ∧ (m, p.2) ∈ b}

variable [Finite α]

noncomputable def task0_0 (e : Links α) :=
  (FiniteLoop.settle (fun s => (clause0 s s)) e)

noncomputable def task0_1 (e : Links α) :=
  (FiniteLoop.settle (fun s => (clause0 s e)) e)

noncomputable def task0_2 (e : Links α) :=
  (FiniteLoop.settle (fun s => (clause0 e s)) e)

noncomputable def task1_0 (e : Links α) (l _r : Set α) :=
  (l ∪ (project (task0_0 e) l))

noncomputable def task1_1 (e : Links α) (l _r : Set α) :=
  ((project (task0_0 e) l) ∪ l)

noncomputable def task2_0 (e : Links α) (_l r : Set α) :=
  (r ∪ (project (converse (task0_0 e)) r))

noncomputable def task2_1 (e : Links α) (_l r : Set α) :=
  ((project (converse (task0_0 e)) r) ∪ r)

noncomputable def task3_0 (e : Links α) (l r : Set α) :=
  ((task1_0 e l r) ∩ (task2_0 e l r))

noncomputable def task3_1 (e : Links α) (l r : Set α) :=
  ((task2_0 e l r) ∩ (task1_0 e l r))

end Research.FrozenGraph
