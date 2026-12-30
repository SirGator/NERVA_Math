module

public import Mathlib.Data.Set.Basic

/-!
# Which groups carry an endpoint decision under exchanges of state?

Each mask selects one of two aligned states independently in each group.
The response includes the entire continuation, not just its first symbol.
-/

@[expose] public section
namespace NERVA.Dynamics.StateExchange

variable {ι Y : Type*} {f : (ι → Bool) → Y} {S T : Set ι}

/-- The two original runs must differ. A sufficient group enforces the
corresponding endpoint whenever all its members come from that endpoint.
Other groups can be mixed arbitrarily. -/
def Sufficient (f : (ι → Bool) → Y) (S : Set ι) : Prop :=
  f (fun _ => false) ≠ f (fun _ => true) ∧
  ∀ (b : Bool) (x : ι → Bool), (∀ i ∈ S, x i = b) → f x = f (fun _ => b)

/-- A sufficient set intersects the switched coordinates of every
counterexample to either endpoint, and conversely. -/
theorem sufficient_iff :
    Sufficient f S ↔
      f (fun _ => false) ≠ f (fun _ => true) ∧
      ∀ (b : Bool) (x : ι → Bool), f x ≠ f (fun _ => b) → ∃ i ∈ S, x i ≠ b := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro b x hx
    by_contra hn
    exact hx (h.2 b x fun i hi => by
      by_contra hh
      exact hn ⟨i, hi, hh⟩)
  · intro h
    refine ⟨h.1, ?_⟩
    intro b x hx
    by_contra hn
    obtain ⟨i, hi, hne⟩ := h.2 b x hn
    exact hne (hx i hi)

theorem Sufficient.mono (h : Sufficient f S) (hst : S ⊆ T) : Sufficient f T :=
  ⟨h.1, fun b x k => h.2 b x fun i hi => k i (hst hi)⟩

/-- Two disjoint sets cannot independently dictate distinct endpoints. -/
theorem Sufficient.intersects (hs : Sufficient f S) (ht : Sufficient f T) :
    ∃ i ∈ S, i ∈ T := by
  classical
  let x := fun i => if i ∈ T then true else false
  have ht' : f x = f (fun _ => true) :=
    ht.2 true x fun i hi => ite_eq_left hi
  by_contra hn
  have hs' : f x = f (fun _ => false) :=
    hs.2 false x fun i hi => ite_eq_right fun ht0 => hn ⟨i, hi, ht0⟩
  exact hs.1 (hs'.symm.trans ht')

def Irreducible (f : (ι → Bool) → Y) (S : Set ι) : Prop :=
  Sufficient f S ∧ ∀ T ⊆ S, Sufficient f T → S ⊆ T

/-- One observed counterexample per member certifies minimality.
It disagrees with that endpoint only at this member within the set.
Outside the set, any combination of sources is permitted. -/
theorem irreducible_iff (hs : Sufficient f S) :
    Irreducible f S ↔ ∀ i ∈ S, ∃ (b : Bool) (x : ι → Bool),
      f x ≠ f (fun _ => b) ∧ x i ≠ b ∧ ∀ j ∈ S, j ≠ i → x j = b := by
  constructor
  · intro h i hi
    by_contra hn
    have hsmall : Sufficient f {j | j ∈ S ∧ j ≠ i} := by
      refine ⟨hs.1, ?_⟩
      intro b x hx
      by_contra hne
      have hxi : x i ≠ b := by
        intro he
        apply hne
        apply hs.2
        intro j hj
        by_cases hji : j = i
        · exact hji.symm ▸ he
        · exact hx j ⟨hj, hji⟩
      exact hn ⟨b, x, hne, hxi, fun j hj hji => hx j ⟨hj, hji⟩⟩
    exact (h.2 {j | j ∈ S ∧ j ≠ i} (fun _ hj => hj.1) hsmall hi).2 rfl
  · intro h
    refine ⟨hs, ?_⟩
    intro T ht hT i hi
    obtain ⟨b, x, hne, _, hrest⟩ := h i hi
    by_contra hout
    exact hne (hT.2 b x fun j hj => hrest j (ht hj) fun hji => hout (hji ▸ hj))

end NERVA.Dynamics.StateExchange
end
