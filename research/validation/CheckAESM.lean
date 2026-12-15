import Research.AESM

/-! LR-0077. Reference prices, flow control, delay reachability and
identity-based scoring. No experimental outputs used as premises. -/
open Research.AESM ResourceDynamics EnergeticStability ConductionPlasticity
  StructuralPlasticity MemoryProtection PathSelfOrganization WiringEconomy GrowthEfficiency

-- Resource quanta and separate service/development semantics.
example : available 64 64 20 = 64 ∧ overflow 64 64 20 = 20 := by
  norm_num [available,overflow]
example : ¬ (65 ≤ available 64 60 29) := by norm_num [available]
example : transfer 10 63 8 64 = 1 ∧ transfer 10 64 8 64 = 0 ∧
    transfer 0 0 8 64 = 0 ∧ transfer 10 0 0 64 = 0 := by decide
example : (20:ℕ) - 25 = 0 ∧ (25:ℕ)-20 = 5 ∧ min 20 25 = (20:ℕ) := by decide
example : (if (8:ℕ) ≤ 2 then 8 else 0) = 0 ∧ 2 ≤ 2 - (if (8:ℕ) ≤ 2 then 8 else 0) :=
  rejection_preserves (by decide) (by decide)
example : ¬ ((2:ℕ) ≤ 20-19) ∧ (2:ℕ) ≤ 29-19 := by decide
example : Admissible 64 (fun _ => 35) (fun _ => 29) (fun _ => 29) := by
  convert saturated_step (cap:=64) (income:=29) (cost:=29)
    (by norm_num) (by norm_num) le_rfl using 1
  norm_num
example (s : ℕ → ℝ) (start : s 0 = 64)
    (h : Admissible 64 s (fun _ => 20) (fun _ => 24)) : False := by
  have limit := deficit_horizon h (δ:=4) (by norm_num) 17 (by intros; norm_num)
  norm_num [start] at limit

-- Contacts, delays and order of arrival in integer microseconds.
example : contact 12 2 = 46 ∧ contact 12 1 * 2 = 66 := by decide
example : demand 1 1 4 20 > demand 1 2 4 0 := by decide
example : (renew {0,1,2} {1} {3}).card = 3 := by decide
example : adjust 3450 3500 100 = 3500 ∧ adjust 1050 1000 100 = 1000 := by decide
example : 0 < adjust 1000 3500 100 ∧ 2 + adjust 1100 1000 100 < 0 + 1100 := by decide
example : ∃ a b : ℕ, a ∈ Set.Icc 1000 3500 ∧ b ∈ Set.Icc 1000 3500 ∧
    1000+a = 3000+b := by rw [synchronizable (by decide) (by decide)]; decide
example : ¬ ∃ a b : ℕ, a ∈ Set.Icc 1000 3500 ∧ b ∈ Set.Icc 1000 3500 ∧
    1000+a = 3501+b := by rw [synchronizable (by decide) (by decide)]; decide
example (a b : ℕ) : 1000 + a*100 ≠ 3001 + b*100 := grid_obstruction (by decide)
example : ready 2 2 9 10 9 9 ∧ ¬ ready 2 2 10 10 9 9 := by unfold ready; decide
example : ¬ eligible 0 16 0 12 15 ∧ eligible 0 16 0 12 16 ∧
    ¬ eligible 0 16 8 12 16 := by unfold eligible; decide

-- Two identities matter. A late replacement or an extra competing
-- response loses the originally discriminating cell.
private def blank : Probe := ⟨∅,∅⟩
private def aOnly : Probe := ⟨{4},∅⟩
private def both : Probe := ⟨{4},{7}⟩
private def retained : Session := ⟨blank,aOnly,aOnly,both,both,both,both⟩
example : pairs retained = 1 := by decide
example : pairs {retained with dropout := ⟨{5},{7}⟩} = 0 := by decide
example : pairs {retained with prior := aOnly} = 0 := by decide
example : pairs {retained with beforeB := both} = 0 := by decide
example : pairs {retained with interference := ⟨{4},{4,7}⟩} = 0 := by decide

-- Exact signed adjustment uses the smaller of step and observed gap.
example : suggestion 1000 3500 1500 100 2000 2075 = 1575 ∧
    suggestion 1000 3500 1500 100 2075 2000 = 1425 ∧
    suggestion 1000 3500 1000 100 2075 2000 = 1000 := by decide
example : suggestion 1000 3500 1500 100 2500 2575 = adjust 1500 1575 100 :=
  target_equivalence (lo:=1000) (hi:=3500) (d:=1500) (target:=1575) 100 1000 (by constructor <;> decide)
example : ¬ ∃ assign : Fin 129 → Fin 128 × Fin 1, Function.Injective assign := by
  rintro ⟨assign,h⟩
  have := founder_limit assign h
  omega
example (s : ℕ → ℕ) (expired : ∀ i, s (i+1) = s i - 1) (initial : s 0 = 16) :
    0 < s 15 ∧ s 16 = 0 := by
  have last := countdown s expired 15
  have endAt := countdown s expired 16
  omega

-- A single parent is separated by at least 6000 µs between emissions.
-- Index zero is rest. Before the first pulse its decay factor is immaterial.
example : Real.exp (-6000/4000) ≤ 1/4 := (parent_decay (by norm_num : (6000:ℝ) ≤ 6000)).2
example : (8:ℝ)/15/4 + 0.4 = 8/15 ∧ (8:ℝ)/15 < 1 := by norm_num
example : ¬ ∃ h : ℝ, 0 ≤ h ∧ h < 1 ∧ h/4 + 0.8 ≤ h := by
  rw [admissible_dose (by norm_num)]
  norm_num
example : (0.8:ℝ)/4 + 0.8 = 1 := by norm_num
example : Real.exp (-8400/4000) ≤ 1/6 := (long_gap_decay (by norm_num : (8000:ℝ) ≤ 8400)).2
example : (24:ℝ)/25/6 + 0.8 = 24/25 ∧ (24:ℝ)/25 < 1 := by norm_num
