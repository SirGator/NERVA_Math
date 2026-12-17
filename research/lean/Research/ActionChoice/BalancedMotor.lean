module

public import Research.ActionChoice.QuorumInterference
public import Research.ActionChoice.OpponentArbitration

@[expose] public section

/-! Two prepared motor ports, one common batch and an inclusive threshold.
Mass means delivered, passively retained drive before the first crossing.
Perfect mirrors give each opponent the same contribution at the same time.
No resets, earlier votes or unmodelled background are included. -/
namespace Research.ActionChoice.BalancedMotor

open MotorInput (packetAt packetMass)
open OpponentArbitration (strictWinner)

noncomputable section

/-- Pair opposite events by a shared index. The unmatched residuals
may differ. Equal packets that arrive together cancel even when the
matched pairs are distributed over several times. -/
theorem matched_cancel {P : Type*} (pairs : Finset P) (arrival mirror : P → ℕ)
    (strength inhibition : P → ℝ) (retain : ℕ → ℝ) (deadline : ℕ)
    (left right : ℝ)
    (matched : ∀ i ∈ pairs, arrival i = mirror i ∧ strength i = inhibition i) :
    left + packetMass pairs arrival strength retain deadline -
      (right + packetMass pairs mirror inhibition retain deadline) = left - right := by
  rw [MotorInput.mass_eq_until_deadline pairs arrival mirror strength inhibition retain
    deadline (fun i hi _ => matched i hi)]
  ring

/-- A common batch with bounded amplitudes. Spatial attenuation must
already be included in the amplitude interval. -/
theorem batch_bounds {P : Type*} (events : Finset P) (arrival : P → ℕ)
    (strength : P → ℝ) (retain : ℕ → ℝ) (deadline : ℕ) {lo hi : ℝ}
    (passive : ∀ age, 0 ≤ retain age) (fresh : retain 0 = 1)
    (same : ∀ i ∈ events, arrival i = deadline)
    (bounds : ∀ i ∈ events, lo ≤ strength i ∧ strength i ≤ hi) :
    events.card * lo ≤ packetMass events arrival strength retain deadline ∧
    packetMass events arrival strength retain deadline ≤ events.card * hi := by
  have constMass (a : ℝ) :
      packetMass events arrival (fun _ => a) retain deadline = events.card * a := by
    rw [MotorInput.same_tick_mass _ _ _ _ _ fresh same]
    simp
  rw [← constMass lo, ← constMass hi]
  exact ⟨QuorumInterference.packet_mass_monotone events arrival retain deadline passive
      (fun i hi => (bounds i hi).1),
    QuorumInterference.packet_mass_monotone events arrival retain deadline passive
      (fun i hi => (bounds i hi).2)⟩

/-- Two opposed net drives cannot simultaneously cross a strictly
positive threshold. A zero threshold would allow both on a tie. -/
theorem exclusive (left right : ℝ) {threshold : ℝ} (positive : 0 < threshold) :
    ¬ (threshold ≤ left - right ∧ threshold ≤ right - left) := by
  rintro ⟨a, b⟩
  linarith

theorem winner_iff {left right threshold : ℝ} (positive : 0 < threshold) :
    strictWinner (left - right) (right - left) threshold ↔ threshold ≤ left - right := by
  exact ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩

/-- Each prepared motor has one guaranteed fallback time. An early
threshold crossing advances that motor's first quorum. -/
def quorum (drive threshold : ℝ) (early fallback : ℕ) : ℕ :=
  if threshold ≤ drive then early else fallback

theorem selection_iff {left right threshold : ℝ} {early fallback lead : ℕ}
    (positive : 0 < threshold) (strict : 0 < lead) (gap : early + lead ≤ fallback) :
    quorum (left - right) threshold early fallback + lead ≤
      quorum (right - left) threshold early fallback ↔
      strictWinner (left - right) (right - left) threshold := by
  rw [winner_iff positive]
  by_cases win : threshold ≤ left - right
  · have lose : ¬threshold ≤ right - left := fun h => exclusive left right positive ⟨win, h⟩
    simp [quorum, win, lose, gap]
  · have latest : quorum (right - left) threshold early fallback ≤ fallback := by
      unfold quorum
      split <;> omega
    rw [iff_false_intro win, iff_false]
    unfold quorum at *
    rw [ite_eq_right win]
    omega

/-- The first-quorum observer waits exactly inside the open two-sided
margin. This includes the case of absent support on both sides. -/
theorem wait_iff {left right threshold : ℝ} {early fallback lead : ℕ}
    (positive : 0 < threshold) (strict : 0 < lead) (gap : early + lead ≤ fallback) :
    (¬ quorum (left - right) threshold early fallback + lead ≤
        quorum (right - left) threshold early fallback) ∧
    (¬ quorum (right - left) threshold early fallback + lead ≤
        quorum (left - right) threshold early fallback) ↔
      |left - right| < threshold := by
  rw [selection_iff positive strict gap, selection_iff positive strict gap,
    winner_iff positive, winner_iff positive, not_le, not_le, abs_lt]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- Exact count criterion only for equal delivered amplitude 1/8.
Here 0.18 lies strictly between one and two such packets. -/
theorem equal_strength_iff (a b : ℕ) :
    strictWinner (a * (0.125 : ℝ) - b * 0.125) (b * 0.125 - a * 0.125) 0.18 ↔
      b + 2 ≤ a := by
  rw [winner_iff (by norm_num)]
  constructor
  · intro h
    by_contra! h'
    have bound : a ≤ b + 1 := by omega
    have cast : (a : ℝ) ≤ b + 1 := by exact_mod_cast bound
    linarith
  · intro h
    have cast : (b : ℝ) + 2 ≤ a := by exact_mod_cast h
    linarith

/-- A guaranteed lead is possible even with nonuniform amplitudes,
if worst-case delivered masses already suffice. -/
theorem robust_winner {left right lo hi threshold : ℝ}
    (positive : 0 < threshold) (floor : lo ≤ left) (cap : right ≤ hi)
    (gap : threshold ≤ lo - hi) :
    strictWinner (left - right) (right - left) threshold :=
  (winner_iff positive).mpr (by linarith)

/-- A finite batch without decay for timing counterexamples. -/
def batch (count arrival deadline : ℕ) : ℝ :=
  packetMass (Finset.range count) (fun _ => arrival) (fun _ => 0.125) (fun _ => 1) deadline

theorem batch_eq (count arrival deadline : ℕ) :
    batch count arrival deadline = if arrival ≤ deadline then count * (0.125 : ℝ) else 0 := by
  by_cases h : arrival ≤ deadline <;> simp [batch, packetMass, packetAt, h]

/-- Both sides have two equal inputs. Only the opponent path from
right to left delivers its two packets one tick late. The early false
lead is irreversible for a first-quorum observer. -/
theorem late_cross_false_lead :
    let onTime := batch 2 20_400 20_400
    let late := batch 2 20_401 20_400
    quorum (onTime - late) 0.18 22_000 38_000 + 50 ≤
      quorum (onTime - onTime) 0.18 22_000 38_000 ∧
    quorum (onTime - onTime) 0.18 22_000 38_000 = 38_000 := by
  norm_num [quorum, batch_eq]

/-- One delayed inhibitory packet suffices if the residual threshold
is below a single delivered contribution. This is a different regime
from the full 0.18 margin. -/
theorem one_late_below_packet {gain threshold : ℝ} (positive : 0 < threshold)
    (strong : threshold ≤ gain) (decision : ℕ) :
    let onTime := packetAt (fun _ => 1) decision decision gain
    let late := packetAt (fun _ => 1) (decision + 1) decision gain
    strictWinner (onTime - late) (onTime - onTime) threshold := by
  simp [packetAt, strictWinner, strong, positive.trans_le strong]

/-- Two packets beat four at an earlier deadline. With both batches
present the passive comparison instead favours the four-packet side.
These are different fixed deadlines, not a reset model. -/
theorem raw_order_reversal :
    let first := batch 2 20_400 20_400 - batch 4 20_401 20_400
    let second := batch 2 20_400 20_401 - batch 4 20_401 20_401
    strictWinner first (-first) 0.18 ∧ strictWinner (-second) second 0.18 := by
  norm_num [strictWinner, batch_eq]

end
end Research.ActionChoice.BalancedMotor
