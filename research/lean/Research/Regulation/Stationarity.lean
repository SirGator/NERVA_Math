module

public import Research.AESM.StructuralPlasticity

@[expose] public section

/-! LR-0079. Stationarity refers to persistent cell coordinates only.
Contacts, weights, delays, births and retirements may change independently. -/
namespace Research.Regulation.Stationarity

open AESM.DynamicGeometry AESM.StructuralPlasticity

def Stationary (g h : Graph) := ∀ v ∈ g.cells, v ∈ h.cells → h.position v = g.position v

/-- A new ID gets the requested initial position. A live ID has priority
over any duplicated proposal and is never moved. -/
def extend (g : Graph) (born : Finset ℕ) (site : ℕ → Point) : Graph :=
  {g with cells := g.cells ∪ born,
          position := fun v => if v ∈ g.cells then g.position v else site v}

theorem old_sites (g : Graph) (born : Finset ℕ) (site : ℕ → Point) :
    Stationary g (extend g born site) ∧ g.cells ⊆ (extend g born site).cells := by
  refine ⟨?_,Finset.subset_union_left⟩
  intro v hv _
  simp [extend,hv]

theorem fresh_site (g : Graph) (born : Finset ℕ) (site : ℕ → Point) {v : ℕ}
    (proposal : v ∈ born) (unused : v ∉ g.cells) :
    v ∈ (extend g born site).cells ∧ (extend g born site).position v = site v := by
  simp [extend,unused,proposal]

/-- Every previously valid contact still refers to the same endpoints,
which remain present. IDs are abstract names, not array addresses. -/
theorem valid_extension {g : Graph} (ok : Valid g) (born : Finset ℕ) (site : ℕ → Point) :
    Valid (extend g born site) ∧ ∀ e ∈ g.links, e ∈ (extend g born site).links ∧
      (extend g born site).src e = g.src e ∧ (extend g born site).dst e = g.dst e := by
  have keep := (old_sites g born site).2
  exact ⟨fun e h => ⟨keep (ok e h).1,keep (ok e h).2.1,(ok e h).2.2⟩,
    fun _ h => ⟨h,rfl,rfl⟩⟩

theorem fixed_length {g h : Graph} (ok : Valid g) (ok' : Valid h) (stat : Stationary g h)
    {e : ℕ} (before : e ∈ g.links) (after : e ∈ h.links)
    (src : h.src e = g.src e) (dst : h.dst e = g.dst e) :
    AESM.DynamicGeometry.length h e = AESM.DynamicGeometry.length g e := by
  obtain ⟨a,b,_⟩ := ok e before
  obtain ⟨c,d,_⟩ := ok' e after
  rw [src] at c
  rw [dst] at d
  unfold AESM.DynamicGeometry.length
  rw [src,dst,stat _ a c,stat _ b d]

theorem permanent_site (g : ℕ → Graph) (v n : ℕ)
    (alive : ∀ i ≤ n, v ∈ (g i).cells)
    (localStep : ∀ i < n, Stationary (g i) (g (i+1))) :
    (g n).position v = (g 0).position v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [localStep n (by omega) _ (alive n (by omega)) (alive _ le_rfl)]
    exact ih (fun i h => alive i (by omega)) (fun i h => localStep i (by omega))

theorem renewal_without_motion {g : Graph} (ok : Valid g) (retired born : Finset ℕ)
    (legal : ∀ e ∈ born, g.src e ∈ g.cells ∧ g.dst e ∈ g.cells ∧ 0 < g.delay e) :
    ∃ h : Graph, Valid h ∧ Stationary g h ∧ h.links = renew g.links retired born ∧
      h.cells = g.cells := by
  exact ⟨{g with links := renew g.links retired born},valid_after g ok retired born legal,
    fun _ _ _ => rfl,rfl,rfl⟩

theorem delay_freedom {g : Graph} (ok : Valid g) (d : ℕ → ℕ)
    (pos : ∀ e ∈ g.links, 0 < d e) :
    Valid {g with delay := d} ∧ Stationary g {g with delay := d} :=
  ⟨fun e h => ⟨(ok e h).1,(ok e h).2.1,pos e h⟩,fun _ _ _ => rfl⟩

/-- Removing and then reusing an ID breaks any endpoint-only check. -/
theorem recycled_identity {p q : Point} (diff : p ≠ q) :
    ∃ g h k : Graph, Stationary g h ∧ Stationary h k ∧ ¬ Stationary g k := by
  let g : Graph := ⟨{0},∅,fun _ => p,fun _ => 0,fun _ => 1,id,id⟩
  refine ⟨g,{g with cells := ∅},{g with position := fun _ => q},?_,?_,?_⟩
  · simp [Stationary]
  · simp [Stationary]
  · simp [Stationary,g,diff.symm]

end Research.Regulation.Stationarity
