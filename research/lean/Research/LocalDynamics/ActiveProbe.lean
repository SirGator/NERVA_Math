module

public import Mathlib

@[expose] public section

/-! E-31 models isolated active tests of a possible sensor path. Each
hypothesis specifies an input port and a delay, or the absence of a path. -/
namespace Research.LocalDynamics.ActiveProbe

abbrev Site := Bool × Fin 3
abbrev Hypothesis := Option Site
abbrev Action := Option Bool

theorem hypothesis_count : Fintype.card Hypothesis = 7 := by decide

/-- An isolated active observation tests exactly one port and delay. -/
def activeReading (hypothesis : Hypothesis) (site : Site) : Bool :=
  decide (hypothesis = some site)

def response (hypothesis : Hypothesis) (action : Action) (time : Fin 3) : Bool :=
  match action with
  | none => false
  | some port => activeReading hypothesis (port, time)

theorem response_true_iff (hypothesis : Hypothesis) (action : Action) (time : Fin 3) :
    response hypothesis action time = true ↔
      ∃ port, action = some port ∧ hypothesis = some (port, time) := by
  cases action <;> simp [response, activeReading]

theorem passive_responses_equal (first second : Hypothesis) :
    response first none = response second none := rfl

theorem full_active_reading_injective : Function.Injective activeReading := by
  intro first second equal
  cases first with
  | none =>
      cases second with
      | none => rfl
      | some site =>
          have hits := congrFun equal site
          simp [activeReading] at hits
  | some site =>
      have hits := congrFun equal site
      simpa [activeReading, eq_comm] using hits

/-- Two distinct isolated port probes identify all seven hypotheses. -/
theorem distinct_port_probes_injective {firstPort secondPort : Bool} (different : firstPort ≠ secondPort) :
    Function.Injective (fun hypothesis : Hypothesis =>
      (response hypothesis (some firstPort), response hypothesis (some secondPort))) := by
  intro first second equal
  apply full_active_reading_injective
  funext site
  obtain ⟨port, time⟩ := site
  have covered : port = firstPort ∨ port = secondPort := by
    cases port <;> cases firstPort <;> cases secondPort <;> simp_all
  rcases covered with rfl | rfl
  · exact congrFun (congrArg Prod.fst equal) time
  · exact congrFun (congrArg Prod.snd equal) time

theorem unprobed_port_matches_no_path (port : Bool) (delay : Fin 3) :
    response (some (!port, delay)) (some port) = response none (some port) := by
  funext time
  cases port <;> simp [response, activeReading]

theorem one_action_not_injective (action : Action) :
    ¬ Function.Injective (fun hypothesis : Hypothesis => response hypothesis action) := by
  intro identified
  cases action with
  | none =>
      exact Option.some_ne_none (false, 0)
        (identified (passive_responses_equal (some (false, 0)) none))
  | some port =>
      exact Option.some_ne_none (!port, 0) (identified (unprobed_port_matches_no_path port 0))

/-- The measured time slots need not be the same for the two ports. -/
def panelReading (panel : Finset Site) (hypothesis : Hypothesis)
    (measured : {site : Site // site ∈ panel}) : Bool :=
  activeReading hypothesis measured.val

/-- A path and the absence of a path give different readings exactly when
that path's particular port and time entry is measured. -/
theorem site_distinguishes_no_path_iff (panel : Finset Site) (site : Site) :
    panelReading panel (some site) ≠ panelReading panel none ↔ site ∈ panel := by
  constructor
  · intro separated
    by_contra missing
    apply separated
    funext measured
    have unequal : site ≠ measured.val := fun he => missing (he ▸ measured.property)
    simp [panelReading, activeReading, unequal]
  · intro present equal
    have same := congrFun equal (⟨site, present⟩ : {site : Site // site ∈ panel})
    simp [panelReading, activeReading] at same

theorem panel_injective_iff_full_coverage (panel : Finset Site) :
    Function.Injective (panelReading panel) ↔ ∀ site : Site, site ∈ panel := by
  constructor
  · intro identified site
    apply (site_distinguishes_no_path_iff panel site).mp
    intro same
    exact Option.some_ne_none site (identified same)
  · intro coverage first second same
    apply full_active_reading_injective
    funext site
    exact congrFun same ⟨site, coverage site⟩

end Research.LocalDynamics.ActiveProbe
