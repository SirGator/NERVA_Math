import Research.Model.SegmentMemory

/-! A rule id represents one local expansion, including the multiset of
roles and the child intent at every nonterminal. This is recognition of
an already typed candidate. The rule identifiers come from the parser. -/
namespace Research.TreeAssembly

inductive Tree where
  | node (rule : ℕ) (children : List Tree)

open Research.TreeAssembly.Tree

/-- At each step every branch gets one fewer level. Siblings can share rules. -/
inductive Build (rules : List ℕ) : ℕ → Tree → Prop where
  | attach {n r cs} : r ∈ rules → (∀ c ∈ cs, Build rules n c) →
      Build rules (n+1) (node r cs)

def fits : ℕ → Tree → Prop
  | 0, _ => False
  | n+1, node _ cs => ∀ c ∈ cs, fits n c

def trace : ℕ → Tree → List ℕ
  | 0, _ => []
  | n+1, node r cs => r :: cs.flatMap (trace n)

def accepts (rules : List ℕ) : ℕ → Tree → Bool
  | 0, _ => false
  | n+1, node r cs => rules.contains r && cs.all (accepts rules n)

variable {rs ss : List ℕ} {n k : ℕ} {t : Tree}

theorem branch {r : ℕ} {cs : List Tree} :
    Build rs (n+1) (node r cs) ↔ r ∈ rs ∧ ∀ c ∈ cs, Build rs n c := by
  constructor
  · intro h
    cases h with
    | attach a b => exact ⟨a,b⟩
  · exact fun h => .attach h.1 h.2

theorem build_iff : Build rs n t ↔ fits n t ∧ trace n t ⊆ rs := by
  induction n generalizing t with
  | zero =>
    simp only [fits,false_and,iff_false]
    intro h
    cases h
  | succ n ih =>
    cases t with
    | node r cs =>
      simp only [branch,ih,fits,trace]
      constructor
      · rintro ⟨hr,h⟩
        refine ⟨fun c hc => (h c hc).1, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with e | hx
        · exact e.symm ▸ hr
        · obtain ⟨c,hc,m⟩ := List.mem_flatMap.mp hx
          exact (h c hc).2 m
      · rintro ⟨h,s⟩
        refine ⟨s (by simp),fun c hc => ⟨h c hc,?_⟩⟩
        intro x hx
        exact s (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,hc,hx⟩))

theorem accepts_iff : accepts rs n t = true ↔ Build rs n t := by
  induction n generalizing t with
  | zero =>
    rw [build_iff]
    simp [accepts,fits]
  | succ n ih =>
    cases t
    simp [accepts,branch,ih]

theorem more_levels (h : Build rs n t) (hk : n ≤ k) : Build rs k t := by
  induction h generalizing k with
  | attach hr _ ih =>
    cases k with
    | zero => omega
    | succ k => exact .attach hr (fun c hc => ih c hc (by omega))

theorem more_rules (h : Build rs n t) (s : rs ⊆ ss) : Build ss n t := by
  obtain ⟨a,b⟩ := build_iff.mp h
  exact build_iff.mpr ⟨a,fun _ m => s (b m)⟩

theorem untrained {r : ℕ} (a : r ∈ trace n t) (b : r ∉ rs) : ¬ Build rs k t := by
  intro h
  have large := more_levels h (Nat.le_max_right n k)
  apply b
  apply (build_iff.mp large).2
  suffices ∀ (i j : ℕ) (x : Tree), i ≤ j → trace i x ⊆ trace j x from
    this n (max n k) t (Nat.le_max_left n k) a
  intro i
  induction i with
  | zero => simp [trace]
  | succ i ih =>
    intro j x le
    cases j with
    | zero => omega
    | succ j =>
      cases x with
      | node r cs =>
        simp only [trace]
        intro y m
        rcases List.mem_cons.mp m with e | m
        · exact List.mem_cons.mpr (.inl e)
        · obtain ⟨c,hc,hy⟩ := List.mem_flatMap.mp m
          exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,hc,ih j c
            (by omega) hy⟩)

/- The store returns an intact child tree, or no child for a literal. -/
variable {Key Child : Type} {store : Key → Option Child} {keys : List Key}
  {seen : List Child}

theorem lookup_range (known : ∀ i c, store i = some c → c ∈ seen) :
    keys.filterMap store ⊆ seen := by
  intro c hc
  obtain ⟨i,_,v⟩ := List.mem_filterMap.mp hc
  exact known i c v

theorem missing_child {wanted : List Child} {c : Child}
    (known : ∀ i v, store i = some v → v ∈ seen) (a : c ∈ wanted) (b : c ∉ seen) :
    keys.filterMap store ≠ wanted := by
  intro eq
  exact b (lookup_range known (eq.symm ▸ a : c ∈ keys.filterMap store))

theorem cover_iff {wanted : List Child} :
    (∃ indices : List Key, indices.filterMap store = wanted) ↔
      ∀ c ∈ wanted, ∃ i, store i = some c := by
  constructor
  · rintro ⟨indices,rfl⟩ c hc
    obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hc
    exact ⟨i,hi⟩
  · induction wanted with
    | nil => exact fun _ => ⟨[],rfl⟩
    | cons c cs ih =>
      intro h
      obtain ⟨i,hi⟩ := h c (by simp)
      obtain ⟨is,his⟩ := ih (fun x hx => h x (List.mem_cons_of_mem c hx))
      exact ⟨i::is,by simp [List.filterMap,hi,his]⟩

/-- The two child alternatives have the same intent and differ in
their local arguments. Rule 1 selects that intent just as rule 2 does. -/
theorem recombination :
    ∃ (train : List Tree) (target : Tree), target ∉ train ∧
      Build (train.flatMap (trace 2)) 2 target ∧
      ¬ Build (train.flatMap (trace 2)) 1 target := by
  refine ⟨[node 1 [node 3 []], node 2 [node 4 []]], node 1 [node 4 []], ?_, ?_, ?_⟩
  · simp
  · rw [← accepts_iff]
    decide
  · rw [← accepts_iff]
    decide

end Research.TreeAssembly
