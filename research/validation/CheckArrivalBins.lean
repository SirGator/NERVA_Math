import Research.Perception.ArrivalBins

open Research.Perception.ArrivalBins

-- Two separate receivers may spike in the very same time bin.
example : spikeCount (Finset.range 2) (fun n => (n, (0 : Fin 1))) = 2 := by
  rw [simultaneous_receivers (Finset.range 2) (fun n => n) (0 : Fin 1)]
  simp [spikeCount, occupied]

-- The same receiver and bin retain just one observation of three events.
example : spikeCount (Finset.range 3) (fun _ => (0 : Fin 1)) = 1 :=
  simultaneous_one _ _ ⟨0, by decide⟩

example : spikeCount (∅ : Finset ℕ) (fun _ => (0 : Fin 1)) = 0 :=
  empty_count _

-- The slot bound rules out exact counting of two arrivals in a one-bin raster.
example (slot : ℕ → Fin 1) : spikeCount (Finset.range 2) slot ≠ 2 := by
  have limit := finite_bins_bound (Finset.range 2) slot
  omega

-- Assigning each incoming event its own slot preserves every event.
example : spikeCount (Finset.range 3) id = 3 := by
  simp [spikeCount, occupied]

-- In the one-receiver raster, a shared occupied slot is still a single bit.
example :
    raster (Finset.range 3) (fun _ => (1 : Fin 2)) (0, 0) = false ∧
      raster (Finset.range 3) (fun _ => (1 : Fin 2)) (0, 1) = true := by
  have slots : occupied (Finset.range 3) (fun _ => (1 : Fin 2)) = {1} :=
    Finset.image_const ⟨0, Finset.mem_range.mpr (by decide : 0 < 3)⟩ (1 : Fin 2)
  simp [raster, slots]

-- A silent group does not get the same readout as a group with only slow spikes.
example : observedFastShare 0 0 = none ∧ observedFastShare 0 1 = some 0 := by
  norm_num [observedFastShare, fastShare]

-- Equal fast-to-slow ratios can preserve order with different count gains.
example : fastShare 3 9 < fastShare 6 2 :=
  (preserved_share_order (f₁ := 1) (s₁ := 3) (f₂ := 3) (s₂ := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2 (by norm_num [fastShare])

-- Excluding zero total does not exclude zero slow count.
example : fastShare 1 0 = fastShare 9 0 :=
  equal_share_of_cross (by decide) (by decide) (by decide)

-- Complete simultaneous collapse ties the two active speed groups at each site.
example :
    (fastShare (spikeCount (Finset.range 3) (fun _ => (0 : ℕ))) 1,
      fastShare 1 (spikeCount (Finset.range 3) (fun _ => (0 : ℕ)))) = (1 / 2, 1 / 2) := by
  have single : spikeCount (Finset.range 3) (fun _ => (0 : ℕ)) = 1 :=
    simultaneous_one _ _ ⟨0, Finset.mem_range.mpr (by decide : 0 < 3)⟩
  rw [single]
  norm_num [fastShare]
