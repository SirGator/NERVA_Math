import Research.Scaling

/-! LR-0074. Arithmetic and failure modes, independent of empirical claims. -/
open Research.Scaling

example : 1280*800*3 = 3072000 := by decide
example : (3072000*2 : ℕ) ⌈/⌉ 16 = 384000 := by decide
example : (1024000*2 : ℕ) ⌈/⌉ 16 = 128000 := by decide
example : (7*3 : ℕ) ⌈/⌉ 10 = 3 := by decide
example : Fintype.card (ReceptorInformation.Frame 0 8) = 1 := by
  rw [ReceptorInformation.frame_count]; decide
example : Fintype.card (ReceptorInformation.Delta 3 2 2) = 19 := by
  rw [ReceptorInformation.delta_count]; decide
example : (DiscreteCapacity.sparse 4 2).card = 11 := by
  rw [DiscreteCapacity.sparse_count]; decide
example : Fintype.card (TemporalCapacity.Onset 5 0) = 1 := by
  rw [TemporalCapacity.onset_count]; decide
example : Fintype.card (TemporalCapacity.Raster 0 8) = 1 := by
  rw [TemporalCapacity.raster_count]; decide
example : Fintype.card (TemporalCapacity.Raster 3 2) = 64 := by
  rw [TemporalCapacity.raster_count]; decide
example : Activity.fraction (n:=0) ∅ = none := rfl
example : ¬ ∃ n, IsLeast (∅ : Set ℕ) n := Feasibility.empty_no_minimum
example (n s : ℕ) (src : Fin s → Fin 1) (dst : Fin s → Fin n)
    (need : ∀ i, 1 ≤ Coverage.degree src i) (cap : ∀ i, Coverage.degree dst i ≤ 0) : False := by
  simpa using (Coverage.direct src dst need cap).1.trans (Coverage.direct src dst need cap).2
example (f : Fin 3 → Fin 3 → Bool) : ¬ RobustCapacity.separated f 1 := by
  intro h
  have bound := RobustCapacity.packing h
  exact (by decide : ¬ 3 * (∑ j ∈ Finset.range 2, Nat.choose 3 j) ≤ 2^3) bound
example (f : Fin 32 → Bool) : (Activity.codes (fun x (_ : Fin 10) => f x)).card < 1024 :=
  lt_of_le_of_lt (Redundancy.synchronized f) (by decide)
example : ∃ ok : ℕ → Prop, ok 512 ∧ ¬ ok 1024 ∧ ok 2048 := Counterexamples.nonmonotone_size
example : ∀ n, Growth.reusable n ≠ Growth.reusable (n+1) :=
  fun n => Ne.symm (Growth.refund_cycle n).2.1
