import NERVA.Development.RelayPaths

/-!
# Propagation delay for synchronous cells with local synaptic state

At a tick the cell first integrates the preceding cells and the incoming
synaptic states together with its own external drive. A local synapse may
then read either endpoint before and after the integration. A cell state
can contain a release detector and its last released activity. No bound on
the lifetime of a stored value or linearity of the dynamics is required.
-/

namespace NERVA.Dynamics.SignalDelay

open NERVA.Development.RelayPaths

variable {N H S X : Type} {E : Edges N}

/-- Two trajectories obey the same local update rules from the same
state. Only the extensional locality laws for this pair of runs are needed.
The graph is fixed during the episode. -/
structure Coupled (E : Edges N) (x y : ℕ → N → X) (h g : ℕ → N → H)
    (s r : ℕ → N → N → S) : Prop where
  cells : ∀ i, h 0 i = g 0 i
  edges : ∀ i j, E i j → s 0 i j = r 0 i j
  integrate : ∀ t j, x t j = y t j → h t j = g t j →
    (∀ i, E i j → h t i = g t i ∧ s t i j = r t i j) →
    h (t + 1) j = g (t + 1) j
  write : ∀ t i j, E i j → s t i j = r t i j →
    h t i = g t i → h t j = g t j →
    h (t + 1) i = g (t + 1) i → h (t + 1) j = g (t + 1) j →
    s (t + 1) i j = r (t + 1) i j

variable {x y : ℕ → N → X} {h g : ℕ → N → H} {s r : ℕ → N → N → S}

/-- A changed external drive requires one integration to enter the state,
followed by at most one directed edge per further integration. -/
def Cone (E : Edges N) (x y : ℕ → N → X) (t : ℕ) (j : N) : Prop :=
  ∃ (d k : ℕ) (i : N), d + k + 1 = t ∧ x d i ≠ y d i ∧ Within E i k j

variable {t : ℕ} {i j : N}

theorem Cone.wait (p : Cone E x y t i) : Cone E x y (t+1) i := by
  obtain ⟨d,k,a,ht,ne,path⟩ := p
  exact ⟨d,k+1,a,by omega,ne,path.pad⟩

theorem Cone.step (p : Cone E x y t i) (edge : E i j) : Cone E x y (t+1) j := by
  obtain ⟨d,k,a,ht,ne,path⟩ := p
  exact ⟨d,k+1,a,by omega,ne,path.step edge⟩

/-- Even a trace written with the new endpoint states cannot skip a hop.
Differences in a synapse must be explained by at least one endpoint's
causal cone. Presence in the cone is necessary, never sufficient. -/
theorem Coupled.propagation (m : Coupled E x y h g s r) (n : ℕ) :
    (∀ j, ¬ Cone E x y n j → h n j = g n j) ∧
    (∀ i j, E i j → ¬ Cone E x y n i → ¬ Cone E x y n j → s n i j = r n i j) := by
  induction n with
  | zero => exact ⟨fun i _ => m.cells i, fun i j e _ _ => m.edges i j e⟩
  | succ n ih =>
    have prev {i} (a : ¬ Cone E x y (n+1) i) : ¬ Cone E x y n i := fun b => a b.wait
    have cells (j) (a : ¬ Cone E x y (n+1) j) : h (n+1) j = g (n+1) j := by
      apply m.integrate n j _ (ih.1 j (prev a))
      · intro i e
        have b : ¬ Cone E x y n i := fun p => a (p.step e)
        exact ⟨ih.1 i b, ih.2 i j e b (prev a)⟩
      · by_contra changed
        exact a ⟨n,0,j,rfl,changed,.start⟩
    exact ⟨cells, fun i j e a b =>
      m.write n i j e (ih.2 i j e (prev a) (prev b))
        (ih.1 i (prev a)) (ih.1 j (prev b)) (cells i a) (cells j b)⟩

/-- If only inputs in a set can differ, an observed difference requires
at least one such source within the elapsed edge budget. -/
theorem Coupled.source (m : Coupled E x y h g s r) {inputs : N → Prop}
    (drive : ∀ d i, x d i ≠ y d i → inputs i)
    (changed : h (t+1) j ≠ g (t+1) j) :
    ∃ i k, inputs i ∧ k ≤ t ∧ Within E i k j := by
  obtain ⟨d,k,i,time,ne,path⟩ := Classical.byContradiction
    (fun no => changed ((m.propagation (t+1)).1 j no))
  exact ⟨i,k,drive d i ne,by omega,path⟩

/-- After any number of relay-only edits, a distinction between the two
drives still requires an original path with the same time budget.
Pruning may destroy the response. New contacts outside the relay rule
are a different experiment. -/
theorem after_edits (graphs : ℕ → Edges N) (n : ℕ)
    (m : Coupled (graphs n) x y h g s r) {inputs : N → Prop}
    (drive : ∀ d i, x d i ≠ y d i → inputs i)
    (edits : ∀ i, inputs i → ∀ u, Edit i j (graphs u) (graphs (u+1)))
    (changed : h (t+1) j ≠ g (t+1) j) :
    ∃ i k, inputs i ∧ k ≤ t ∧ Within (graphs 0) i k j := by
  obtain ⟨a,k,p,lt,reach⟩ := m.source drive changed
  exact ⟨a,k,p,lt,no_shorter_paths graphs (edits a p) n reach⟩

end NERVA.Dynamics.SignalDelay
