module

public import Research.Ladder.Composition

@[expose] public section

/-! LR-0083. Three diagnostics evaluated on matched starting items.
A response represented by a map requires a unique outcome; a missing
or ambiguous outcome may be represented as a separate outcome. -/
namespace Research.LinkStudy.Composition
open Finset

variable {X Y Z W : Type*}

theorem three_links (f u : X → Y) (g v : Y → Z) (h w : Z → W) (x : X) :
    u x = f x ∧ v (u x) = g (f x) ∧ w (v (u x)) = h (g (f x)) ↔
    u x = f x ∧ v (f x) = g (f x) ∧ w (g (f x)) = h (g (f x)) := by
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a,(Ladder.Composition.correct_chain f u g v x).mp ⟨a,b⟩ |>.2,by rwa [b] at c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨a,by rw [a,b],by rw [a,b,c]⟩

theorem wrong_endpoint (f u : X → Y) (g v : Y → Z) (h w : Z → W) (x : X)
    (error : w (v (u x)) ≠ h (g (f x))) :
    u x ≠ f x ∨ v (f x) ≠ g (f x) ∨ w (g (f x)) ≠ h (g (f x)) := by
  by_contra! h
  exact error ((three_links ..).mpr h).2.2

variable [DecidableEq X] [DecidableEq Y]

def missed (cases a b c : Finset X) := cases \ (a ∩ b ∩ c)

theorem union_of_misses (cases a b c : Finset X) :
    missed cases a b c = (cases \ a) ∪ (cases \ b) ∪ (cases \ c) := by
  ext i
  simp only [missed,mem_sdiff,mem_inter,mem_union]
  tauto

theorem accumulated (cases a b c : Finset X) :
    (missed cases a b c).card ≤ (cases \ a).card + (cases \ b).card + (cases \ c).card := by
  rw [union_of_misses]
  exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)

theorem joint_floor {cases a b c : Finset X} (ha : a ⊆ cases) (hb : b ⊆ cases)
    (hc : c ⊆ cases) : a.card + b.card + c.card ≤ 2*cases.card + (a ∩ b ∩ c).card := by
  have first := card_union_add_card_inter a b
  have second := card_union_add_card_inter (a ∩ b) c
  have cap := card_le_card (union_subset ha hb)
  have last := card_le_card (union_subset ((inter_subset_left : a ∩ b ⊆ a).trans ha) hc)
  omega

omit [DecidableEq X] in
/-- A permutation or any other injection cannot multiply the number
of bad initial items when a list of failed intermediate cues is pulled back. -/
theorem transport (f : X → Y) (inj : Function.Injective f) (starts : Finset X)
    (bad : Finset Y) :
    (starts.filter (fun x => f x ∈ bad)).card ≤ bad.card := by
  rw [← card_image_of_injective _ inj]
  apply card_le_card
  intro i hi
  obtain ⟨x,h,rfl⟩ := mem_image.mp hi
  exact (mem_filter.mp h).2

theorem bottleneck :
    ∃ (f : ℕ → ℕ) (bad : Finset ℕ), bad.card = 1 ∧
      ((range 4).filter (fun x => f x ∈ bad)).card = 4 :=
  ⟨fun _ => 0,{0},by decide⟩

/-- All three direct rates are 3/4 in both designs. Aligned errors lose
one joint item; disjoint errors lose three. -/
theorem different_alignment :
    ∃ a b c : Finset ℕ, a ⊆ range 4 ∧ b ⊆ range 4 ∧ c ⊆ range 4 ∧
      a.card = 3 ∧ b.card = 3 ∧ c.card = 3 ∧
      (missed (range 4) a a a).card = 1 ∧ (missed (range 4) a b c).card = 3 :=
  ⟨{1,2,3},{0,2,3},{0,1,3},by decide⟩

end Research.LinkStudy.Composition
