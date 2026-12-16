module

public import Research.Perception.EnsembleCompetition
public import Research.Scaling.Projection

@[expose] public section

/-! LR-0090-D. Context is local state carried into a cue window.
The reduced model independently tests coactivity, access and routing. -/
namespace Research.Perception.ContextRouting

open EnsembleCompetition Selectivity.LocalCompetition

/-- A deterministic continuation gets identical arguments when both
the cue and the encoded local context collide. -/
theorem same_encoded_state {X Y S Z : Type*} (encode : X → Y) (step : Y → S → Z)
    {a b : X} {cue₁ cue₂ : S} (sameContext : encode a = encode b)
    (sameCue : cue₁ = cue₂) : step (encode a) cue₁ = step (encode b) cue₂ :=
  Scaling.Projection.collision encode (fun cue state => step state cue) sameCue sameContext

theorem distinguishability_needed {X Y S Z : Type*} (encode : X → Y) (step : Y → S → Z)
    {a b : X} (cue : S) (different : step (encode a) cue ≠ step (encode b) cue) :
    encode a ≠ encode b :=
  fun collision => different (same_encoded_state encode step collision rfl)

/-- A single local Hebbian update per afferent. Binary coactivity is
the specialization of this rule to pre and post values in {0, 1}. -/
def hebb (weight rate pre post : ℝ) : ℝ :=
  weight + rate * pre * post

theorem no_unpaired_update (weight rate pre post : ℝ) (unpaired : pre = 0 ∨ post = 0) :
    hebb weight rate pre post = weight := by
  rcases unpaired with h | h <;> simp [h, hebb]

theorem paired_diff (weight rate pre post : ℝ)
    (positive : 0 < rate * pre * post) :
    weight < hebb weight rate pre post := by
  unfold hebb
  linarith

/-- With one context path transmitting at a time, the same cue has two
possible continuations. The path contributions use the probe activity
at their presynaptic endpoints and the acquired weights. -/
def contextSplit (directLeft directRight weightLeft weightRight
    stateLeft stateRight θ : ℝ) : Prop :=
  splitAt (directLeft + weightLeft * stateLeft) directRight
    (directRight + weightRight * stateRight) directLeft θ

theorem routed_iff (dL dR wL wR aL aR θ : ℝ) :
    contextSplit dL dR wL wR aL aR θ ↔
      dL < θ ∧ dR < θ ∧ θ - dL ≤ wL * aL ∧ θ - dR ≤ wR * aR := by
  unfold contextSplit splitAt selective
  constructor
  · rintro ⟨⟨left, rivalRight⟩, ⟨right, rivalLeft⟩⟩
    exact ⟨rivalLeft, rivalRight, by linarith, by linarith⟩
  · rintro ⟨rivalLeft, rivalRight, left, right⟩
    exact ⟨⟨by linarith, rivalRight⟩, ⟨by linarith, rivalLeft⟩⟩

theorem paired_suffices {d w rate pre post activity θ : ℝ}
    (baseline : d + w * activity < θ)
    (paired : θ ≤ d + hebb w rate pre post * activity)
    (lower : 0 ≤ w * activity) :
    contextSplit d d (hebb w rate pre post) (hebb w rate pre post) activity activity θ ∧
      ¬ contextSplit d d w w activity activity θ := by
  have quiet : d < θ := by linarith
  constructor
  · exact ⟨⟨paired, quiet⟩, ⟨paired, quiet⟩⟩
  · intro response
    exact baseline.not_ge response.1.1

theorem cut_left {dL dR wL wR aL aR θ : ℝ}
    (previous : contextSplit dL dR wL wR aL aR θ) :
    ¬ contextSplit dL dR 0 wR aL aR θ ∧
      selective (dR + wR * aR) dL θ := by
  exact ⟨fun cut => previous.2.2.not_ge (by simpa using cut.1.1), previous.2⟩

end Research.Perception.ContextRouting
