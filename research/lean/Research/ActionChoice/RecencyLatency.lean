module

public import Research.ActionChoice.CameraEndpoint

@[expose] public section

/-! A motor vote has a quoring time or is absent. Delay is measured at
the vote, after recruitment. A finite repeated-use bound requires a
positive net increment in an unchanged context and an in-window rival. -/
namespace Research.ActionChoice.RecencyLatency

def wins (lead deadline : ℕ) (candidate rival : Option ℕ) : Prop :=
  match candidate with
  | none => False
  | some time =>
    time ≤ deadline ∧ match rival with
      | none => True
      | some other => other ≤ deadline → time + lead ≤ other

theorem least_delay (fast slow lag lead : ℕ) :
    slow + lead ≤ fast + lag ↔ slow + lead - fast ≤ lag := by
  omega

theorem sole_wins (lead deadline base penalty : ℕ) :
    wins lead deadline (some (base + penalty)) none ↔ base + penalty ≤ deadline := by
  simp [wins]

/-- Eligibility under a window measured from the earliest effective quorum,
as in Baby-1. Adding a latency penalty leaves absent quorums absent. -/
def inRelativeWindow {Port : Type*} (quorum : Port → Option ℕ)
    (penalty : Port → ℕ) (width : ℕ) (port : Port) : Prop :=
  ∃ t, (quorum port).map (· + penalty port) = some t ∧
    ∀ q u, (quorum q).map (· + penalty q) = some u → t ≤ u + width

theorem relative_window_sole_quorum {Port : Type*} (quorum : Port → Option ℕ)
    (penalty : Port → ℕ) (width : ℕ) {sole port : Port} {t : ℕ}
    (observed : quorum sole = some t)
    (absent : ∀ q, q ≠ sole → quorum q = none) :
    inRelativeWindow quorum penalty width port ↔ port = sole := by
  constructor
  · rintro ⟨u, arrived, _⟩
    by_contra different
    simp [absent port different] at arrived
  · intro selected
    subst port
    refine ⟨t + penalty sole, by simp [observed], ?_⟩
    intro q u arrived
    by_cases equal : q = sole
    · subst q
      simp [observed] at arrived
      omega
    · simp [absent q equal] at arrived

def load (cap gain confirmations : ℕ) : ℕ := min cap (confirmations * gain)

theorem load_step (cap gain confirmations : ℕ) :
    load cap gain (confirmations + 1) = min cap (load cap gain confirmations + gain) := by
  simp only [load, Nat.add_mul, Nat.one_mul]
  omega

def horizon (gap otherBound lead gain : ℕ) : ℕ :=
  (gap + otherBound + lead + gain - 1) / gain

private theorem horizon_mul (gap otherBound lead : ℕ) {gain : ℕ} (positive : 0 < gain) :
    gap + otherBound + lead ≤ horizon gap otherBound lead gain * gain := by
  unfold horizon
  have remainder := Nat.mod_lt (gap + otherBound + lead + gain - 1) positive
  have split := Nat.mod_add_div (gap + otherBound + lead + gain - 1) gain
  rw [Nat.mul_comm gain] at split
  omega

/-- Following enough same-context confirmations of the fast candidate,
the alternate wins the pair at the specified lead. Other competitors
may still win or tie the alternate in a larger race. -/
theorem recency_switch {fast slow gap otherBound lead cap gain count otherPenalty deadline : ℕ}
    (baseGap : slow ≤ fast + gap) (rivalBound : otherPenalty ≤ otherBound)
    (positive : 0 < gain) (decisive : 0 < lead)
    (capEnough : gap + otherBound + lead ≤ cap)
    (confirmations : horizon gap otherBound lead gain ≤ count)
    (alternateInside : slow + otherPenalty ≤ deadline) :
    wins lead deadline (some (slow + otherPenalty)) (some (fast + load cap gain count)) ∧
      ¬ wins lead deadline (some (fast + load cap gain count)) (some (slow + otherPenalty)) := by
  have accumulated := (horizon_mul gap otherBound lead positive).trans
    (Nat.mul_le_mul_right gain confirmations)
  have required : gap + otherBound + lead ≤ load cap gain count := le_min capEnough accumulated
  have order : slow + otherPenalty + lead ≤ fast + load cap gain count := by omega
  refine ⟨⟨alternateInside, fun _ => order⟩, ?_⟩
  rintro ⟨_, earlier⟩
  have reverse := earlier alternateInside
  omega

/-- Port order is down, up, left, right. Penalize the last winner for
one opportunity, without removing its vote from the window. -/
def fastVote (last port : Fin 4) : ℕ :=
  19_001 + 80 * port.val + if port = last then 210 else 0

theorem vertical_races :
    (∀ port, port ≠ 1 → wins 50 43_000 (some (fastVote 0 1)) (some (fastVote 0 port))) ∧
      (∀ port, port ≠ 0 → wins 50 43_000 (some (fastVote 1 0)) (some (fastVote 1 port))) := by
  constructor
  · intro port
    fin_cases port <;> unfold wins <;> decide
  · intro port
    fin_cases port <;> unfold wins <;> decide

def planeStep (pose : ℕ × ℕ) (port : Fin 4) : ℕ × ℕ :=
  if port = 0 then (pose.1, CameraEndpoint.advance 4 .left pose.2)
  else if port = 1 then (pose.1, CameraEndpoint.advance 4 .right pose.2)
  else if port = 2 then (CameraEndpoint.advance 4 .left pose.1, pose.2)
  else (CameraEndpoint.advance 4 .right pose.1, pose.2)

def alternatingPose : ℕ → ℕ × ℕ
  | 0 => (2, 2)
  | n + 1 => planeStep (alternatingPose n) (if n % 2 = 0 then 0 else 1)

/-- Alternating the two vertical choices can keep the camera in two poses
even though the horizontal choices remain valid votes. -/
theorem vertical_pose_cycle (n : ℕ) :
    alternatingPose n = if n % 2 = 0 then (2, 2) else (2, 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases even : n % 2 = 0
    · have odd : (n + 1) % 2 ≠ 0 := by omega
      simp [alternatingPose, ih, even, odd, planeStep, CameraEndpoint.advance]
    · have nextEven : (n + 1) % 2 = 0 := by omega
      simp [alternatingPose, ih, even, nextEven, planeStep, CameraEndpoint.advance]

end Research.ActionChoice.RecencyLatency
