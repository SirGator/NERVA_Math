namespace NERVA.Token.SequenceReplay

variable {Input State Trace Seed Cotangent Contribution : Type}

/-- Record the trace of each pure forward step, in chronological order. -/
def record (step : State → Input → State × Trace) :
    State → List Input → State × List Trace
  | state, [] => (state, [])
  | state, input :: inputs =>
    let (next, trace) := step state input
    let (final, traces) := record step next inputs
    (final, trace :: traces)

/-- Reverse a recorded run, retaining local contributions in chronological order.
Each trace carries the output seed paired with that step. -/
def reverseTrace (pullback : Trace × Seed → Cotangent → Cotangent × Contribution) :
    List (Trace × Seed) → Cotangent → Cotangent × List Contribution
  | [], outgoing => (outgoing, [])
  | trace :: traces, outgoing =>
    let (boundary, contributions) := reverseTrace pullback traces outgoing
    let (incoming, contribution) := pullback trace boundary
    (incoming, contribution :: contributions)

/-- Pair the downstream seed with its step without letting it affect the forward state. -/
def seededStep (step : State → Input → State × Trace) (state : State) (item : Input × Seed) :
    State × (Trace × Seed) :=
  let (next, trace) := step state item.1
  (next, (trace, item.2))

theorem record_append (step : State → Input → State × Trace)
    (left right : List Input) (initial : State) :
    record step initial (left ++ right) =
      let (boundary, first) := record step initial left
      let (final, second) := record step boundary right
      (final, first ++ second) := by
  induction left generalizing initial with
  | nil => simp [record]
  | cons input rest ih =>
    simp [record, ih]

theorem reverseTrace_append
    (pullback : Trace × Seed → Cotangent → Cotangent × Contribution)
    (left right : List (Trace × Seed)) (outgoing : Cotangent) :
    reverseTrace pullback (left ++ right) outgoing =
      let (boundary, second) := reverseTrace pullback right outgoing
      let (incoming, first) := reverseTrace pullback left boundary
      (incoming, first ++ second) := by
  induction left with
  | nil => simp [reverseTrace]
  | cons trace rest ih =>
    simp [reverseTrace, ih]

/-- At each boundary, reconstruct the segment-specific trace from its input state.
This pure specification abstracts from when the boundary snapshots are captured. -/
def replay (step : State → Input → State × Trace)
    (pullback : Trace × Seed → Cotangent → Cotangent × Contribution) :
    State → List (List (Input × Seed)) → Cotangent → Cotangent × List Contribution
  | _, [], outgoing => (outgoing, [])
  | initial, segment :: segments, outgoing =>
    let (boundary, traces) := record (seededStep step) initial segment
    let (boundarySeed, later) := replay step pullback boundary segments outgoing
    let (initialSeed, here) := reverseTrace pullback traces boundarySeed
    (initialSeed, here ++ later)

/-- Arbitrary segmentation preserves the initial-state cotangent and all ordered
contributions, given deterministic forward transitions and identical local pullbacks. -/
theorem replay_eq_full (step : State → Input → State × Trace)
    (pullback : Trace × Seed → Cotangent → Cotangent × Contribution)
    (segments : List (List (Input × Seed))) (initial : State) (outgoing : Cotangent) :
    replay step pullback initial segments outgoing =
      reverseTrace pullback (record (seededStep step) initial segments.flatten).2 outgoing := by
  induction segments generalizing initial with
  | nil => simp [replay, record, reverseTrace]
  | cons segment segments ih =>
    simp [replay, ih, record_append, reverseTrace_append]

end NERVA.Token.SequenceReplay
