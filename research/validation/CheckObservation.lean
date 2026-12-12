import Research.Model.Observation

/-! Paired sensory probes in frozen forks. These implications concern matched
contexts. A group can change both responses without mediating a distinction. -/
namespace Research.Observation.Probe

variable {Stimulus Readout : Type}

def loses (intact blocked : Stimulus → Readout) (a b : Stimulus) :=
  intact a ≠ intact b ∧ blocked a = blocked b

theorem witness (f g : Stimulus → Readout) (a b : Stimulus) (h : loses f g a b) :
    f a ≠ g a ∨ f b ≠ g b := by
  by_cases ha : f a = g a
  · exact Or.inr fun hb => h.1 (ha.trans (h.2.trans hb.symm))
  · exact Or.inl ha

-- For a deterministic decoder, collapse of a motor distinction suffices
-- for a lost action contrast only if that contrast was originally visible.
theorem decode {Action : Type} (decode : Readout → Action)
    (f g : Stimulus → Readout) (a b : Stimulus)
    (before : decode (f a) ≠ decode (f b)) (collapse : g a = g b) :
    loses (decode ∘ f) (decode ∘ g) a b :=
  ⟨before, congrArg decode collapse⟩

theorem upstream {Action : Type} (decode : Readout → Action)
    (f : Stimulus → Readout) (a b : Stimulus) (h : decode (f a) ≠ decode (f b)) :
    f a ≠ f b := fun he => h (congrArg decode he)

theorem insensitive : ∃ f g : Bool → Bool,
    (∀ x, f x ≠ g x) ∧ (∀ x y, ¬loses f g x y) := by
  refine ⟨id, Bool.not, ?_, ?_⟩
  · intro x
    cases x <;> decide
  · intro x y
    cases x <;> cases y <;> unfold loses <;> decide

-- A common exposure of the two branches is essential. Even pure copying
-- separates the outputs when histories differ and neither sees a stimulus.
theorem history : ∃ f : Bool → Bool → Bool,
    (∀ h x y, f h x = f h y) ∧ f true true ≠ f false false :=
  ⟨fun h _ => h, fun _ _ _ => rfl, by decide⟩

-- A balanced intervention conserves the total count for every target/sign
-- stratum. Equal counts imply neither equal weights nor equal outcomes.
theorem balanced {Edge Stratum : Type} (bucket : Edge → Stratum)
    (pairs : List (Edge × Edge))
    (ok : ∀ p ∈ pairs, bucket p.1 = bucket p.2) :
    pairs.map (fun p => bucket p.1) = pairs.map (fun p => bucket p.2) :=
  List.map_congr_left ok

theorem same_count :
    ∃ a b : List Nat, a.length = b.length ∧ a.sum ≠ b.sum :=
  ⟨[1], [2], rfl, by decide⟩

-- Comparing two images per environment. A strict integer gap certifies a
-- unique nearest partner in the opposite half, including the reversed split.
theorem nearest {Label : Type} (distance : Label → Label → Nat) (i : Label)
    (margin : ∀ j, i ≠ j → distance i i < distance i j) :
    ∃! k, ∀ j, distance i k ≤ distance i j := by
  refine ⟨i, ?_, ?_⟩
  · intro j
    by_cases h : i = j
    · rw [h]
    · exact Nat.le_of_lt (margin j h)
  · intro k best
    by_contra h
    exact (margin k (Ne.symm h)).not_ge (best i)

theorem robust (withinClass betweenClass observedWithin observedBetween ε : Nat)
    (gap : withinClass + 2 * ε < betweenClass)
    (driftWithin : observedWithin ≤ withinClass + ε)
    (driftBetween : betweenClass ≤ observedBetween + ε) :
    observedWithin < observedBetween := by omega

-- A bounded number of distinguishable cases is a ceiling on improvement.
-- An initially perfect split cannot detect a strict gain from exposure.
theorem ceiling (before after bound : Nat)
    (saturated : before = bound) (bounded : after ≤ bound) : ¬before < after := by omega

-- Equal responses to all images cannot meet either strict-pair criterion.
theorem collapsed (d : Nat) : ¬d < d := Nat.lt_irrefl _

end Research.Observation.Probe
