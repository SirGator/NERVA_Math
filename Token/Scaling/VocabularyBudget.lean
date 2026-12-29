import Token.Scaling.DirectBudget
import Token.Scaling.NeuronBudget

/-!
# Exact vocabulary capacity for direct token ports

Holding the neuron count and degree fixed leaves the trainable scalar and
edge budgets unchanged. The constraint on vocabulary comes from port
coverage. Each learned BPE merge adds one vocabulary entry.
-/

namespace NERVA.Token.DirectBudget

theorem minimum_mono (d : ℕ) : Monotone (fun v => minimum v d) := by
  intro a b hab
  have hs : sources a d ≤ sources b d :=
    Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right hab 1)) 1
  change minimum a d ≤ minimum b d
  unfold minimum interiorFor
  omega

private theorem vocabulary_upper {v d n : ℕ} (h : minimum v d ≤ n) :
    v ≤ (n - d) / 2 := by
  unfold minimum at h
  omega

/-- Same upper-midpoint bisection as the cyclic size search, with the
vocabulary as variable and the required neuron count as cost. -/
def maximumVocabulary (n d : ℕ) : Option ℕ :=
  if minimum 1 d ≤ n then
    some (Budget.search (fun v => minimum v d) n 1 ((n - d) / 2))
  else none

/-- At positive degree this is the greatest vocabulary satisfying both
slot requirements, or no positive vocabulary is feasible. -/
theorem maximumVocabulary_spec (n d : ℕ) (hd : 0 < d) :
    match maximumVocabulary n d with
    | some cap => IsGreatest {v | 0 < v ∧ slots v d n} cap
    | none => ∀ v, 0 < v → ¬slots v d n := by
  unfold maximumVocabulary
  split_ifs with h
  · obtain ⟨pos, _, fits, greatest⟩ :=
      Budget.search_spec _ n 1 _ (minimum_mono d) (vocabulary_upper h) h
    refine ⟨⟨pos, (minimum_le_iff pos hd n).mp fits⟩, ?_⟩
    intro v hv
    have hc := (minimum_le_iff hv.1 hd n).mpr hv.2
    exact greatest v (vocabulary_upper hc) hc
  · intro v hv slotsV
    exact h ((minimum_mono d hv).trans ((minimum_le_iff hv hd n).mpr slotsV))

/-- The trainer preserves all base characters. Any number of learned
merges up to the cap is safe, even if learning stops earlier. -/
theorem merge_limit {n d cap alphabet requested learned : ℕ}
    (hd : 0 < d) (ha : 0 < alphabet) (fits : slots alphabet d n)
    (computed : maximumVocabulary n d = some cap)
    (count : learned ≤ min requested (cap - alphabet)) :
    learned ≤ requested ∧ slots (alphabet + learned) d n ∧
      ∀ k, slots (alphabet + k) d n → k ≤ cap - alphabet := by
  have spec := maximumVocabulary_spec n d hd
  rw [computed] at spec
  change IsGreatest {v | 0 < v ∧ slots v d n} cap at spec
  have base : alphabet ≤ cap := spec.2 ⟨ha, fits⟩
  have bound : alphabet + learned ≤ cap := by omega
  refine ⟨by omega, (minimum_le_iff (by omega) hd n).mp ?_, ?_⟩
  · exact (minimum_mono d bound).trans ((minimum_le_iff spec.1.1 hd n).mpr spec.1.2)
  · intro k hk
    have : alphabet + k ≤ cap := spec.2 ⟨by omega, hk⟩
    omega

example : maximumVocabulary 50 8 = some 21 := by decide +kernel
example : maximumVocabulary 937 16 = some 450 := by decide +kernel
example : maximumVocabulary 1_000_000 4 = some 432432 := by decide +kernel

end NERVA.Token.DirectBudget
