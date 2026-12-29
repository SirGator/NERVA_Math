module

public import Mathlib.Data.Finset.Card

/-!
# When does a discrimination task force the use of an input feature?

`test a b` requires a different answer to b after observing a than to
a itself. A projection must separate these pairs. The data force a given
coordinate exactly when some tested pair differs there alone. This is a
condition on the examples. It makes no assumption that a learner actually
uses a projection, or learns the rule from the examples.
-/
@[expose] public section

namespace NERVA.Dynamics.MinimalPairs

variable {Q J X A : Type*} (value : Q → J → X) (test : Q → Q → Prop)

/-- The chosen features separate every required pair. -/
def Separates (keep : J → Prop) : Prop :=
  ∀ a b, test a b → ∃ j, keep j ∧ value a j ≠ value b j

/-- Only the specified feature changes, and that change is real. -/
def Minimal (j : J) (a b : Q) : Prop :=
  value a j ≠ value b j ∧ ∀ k, k ≠ j → value a k = value b k

/-- The converse uses the projection onto every feature except j.
Full separability rules out contradictory targets for identical inputs. -/
theorem required_iff (full : Separates value test (fun _ => True)) (j : J) :
    (∀ keep, Separates value test keep → keep j) ↔
      ∃ a b, test a b ∧ Minimal value j a b := by
  constructor
  · intro required
    by_contra absent
    have sufficient : Separates value test (fun k => k ≠ j) := by
      intro a b pair
      by_contra missed
      have agree : ∀ k, k ≠ j → value a k = value b k := by
        intro k ne
        by_contra hit
        exact missed ⟨k, ne, hit⟩
      obtain ⟨k, _, different⟩ := full a b pair
      by_cases eq : k = j
      · subst k
        exact absent ⟨a, b, pair, different, agree⟩
      · exact different (agree k eq)
    exact required _ sufficient rfl
  · rintro ⟨a, b, pair, _, agree⟩ keep sep
    obtain ⟨k, kept, change⟩ := sep a b pair
    by_cases h : k = j
    · exact h ▸ kept
    · exact (change (agree k h)).elim

/-- A correct matched response and a correct rejection force the
continuation to distinguish two queries. This holds for any encoding. -/
theorem responses_differ {S : Type*} (encode : Q → S) (ask : S → A)
    {a b : Q} {answer missing : A} (distinct : answer ≠ missing)
    (yes : ask (encode a) = answer) (no : ask (encode b) = missing) :
    encode a ≠ encode b := by
  intro same
  exact distinct (yes.symm.trans ((congrArg ask same).trans no))

open Finset

/-- Count anchors with a diagnostic pair on which a change at j has
no effect. For these anchors at least one of the two answers is wrong.
The response can depend arbitrarily on both the history and the query. -/
theorem complete_add_unresponsive_le (anchors : Finset Q) (j : J)
    (reply : Q → Q → A) (answer : A) (missing : A) (different : answer ≠ missing) :
    by classical exact
      #{a ∈ anchors | reply a a = answer ∧ ∀ b, test a b → reply a b = missing} +
      #{a ∈ anchors | ∃ b, test a b ∧ Minimal value j a b ∧ reply a a = reply a b}
      ≤ #anchors := by
  classical
  let good := fun a => reply a a = answer ∧ ∀ b, test a b → reply a b = missing
  let blind := fun a => ∃ b, test a b ∧ Minimal value j a b ∧ reply a a = reply a b
  have separate : Disjoint (anchors.filter good) (anchors.filter blind) := by
    refine disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨_, yes, no⟩ := mem_filter.mp ha
    obtain ⟨_, b, pair, _, same⟩ := mem_filter.mp hb
    exact different (yes.symm.trans (same.trans (no b pair)))
  rw [← card_union_of_disjoint separate]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

/-- Even an encoder that responds to every single-coordinate substitution
may ignore order. A valid same-bag foil for every anchor rules out every
encoder that factors through that bag, independent of the decoder. -/
theorem no_complete_of_invariant {B : Type*}
    (anchors : Finset Q) (bag : Q → B) (readout : Q → B → A)
    (answer missing : A) (different : answer ≠ missing)
    (foil : ∀ a ∈ anchors, ∃ b, test a b ∧ bag a = bag b) :
    ∀ a ∈ anchors, readout a (bag a) = answer →
      ∃ b, test a b ∧ readout a (bag b) ≠ missing := by
  intro a ha yes
  obtain ⟨b, pair, same⟩ := foil a ha
  exact ⟨b, pair, by rwa [← same, yes]⟩

end NERVA.Dynamics.MinimalPairs
