import Reference.DynamicalSystems.Coincidence
import Research.Model.RecruitedProtection

/-! # Übergang von zeitgestempelten Ankünften zum diskreten Abgleich

Pro Pool wird der Startzeitpunkt der Beobachtung vorgegeben. Die Aussage
betrifft dieselbe Entscheidung unter Zeitversatz bei unveränderten Quellen.
-/

namespace Research.RecruitedNetwork

open Reference.Coincidence

structure TimedVolley where
  firstArrival : ℕ
  arrivals : List (Arrival (Fin 4))

def TimedVolley.observe (width : ℕ) (volley : TimedVolley) : Signal 4 :=
  Reference.Coincidence.observe volley.firstArrival width volley.arrivals

def TimedVolley.Contained (width : ℕ) (volley : TimedVolley) : Prop :=
  ∀ arrival ∈ volley.arrivals,
    volley.firstArrival ≤ arrival.time ∧ arrival.time ≤ volley.firstArrival + width

/-- Unter derselben Quellenfolge sind beliebige Zeitstempel im jeweiligen
Fenster für das diskrete Lernmodell beobachtungsäquivalent. -/
theorem timed_observation_eq_sources (width : ℕ) (volleys : List TimedVolley)
    (h : ∀ volley ∈ volleys, volley.Contained width) :
    volleys.map (TimedVolley.observe width) =
      volleys.map (fun volley => sourceMask volley.arrivals) := by
  induction volleys with
  | nil => rfl
  | cons volley remaining ih =>
    have head : volley.observe width = sourceMask volley.arrivals :=
      observe_of_contained (h volley List.mem_cons_self)
    have tail := ih (fun v hv => h v (List.mem_cons_of_mem volley hv))
    simp only [List.map_cons, head, tail]

/-- Zeitversatz innerhalb des jeweiligen Fensters ändert den erworbenen
Zustand nicht, für jedes festgelegte Startnetz und jede Zellpriorität. -/
theorem timed_run_eq_sources (seed : Seed) (rule : MatchRule) (st : State) (width : ℕ)
    (volleys : List TimedVolley) (h : ∀ volley ∈ volleys, volley.Contained width) :
    (volleys.map (TimedVolley.observe width)).foldl (stepWith rule seed) st =
      (volleys.map (fun volley => sourceMask volley.arrivals)).foldl (stepWith rule seed) st := by
  rw [timed_observation_eq_sources width volleys h]

/-- Wenn zwei Zeitfenster die bekannten disjunkten Paare erfassen,
bleibt ihr nativer Teilreizabruf unter jeder weiteren beobachteten Folge. -/
theorem covered_timed_recall_preserved (seed : Seed) (width : ℕ)
    (initial suffix : List TimedVolley) (cue : Fin 4)
    (h : initial.map (TimedVolley.observe width) = trainingPairs) :
    readoutWith .covered seed
      (runWith .covered seed ((initial ++ suffix).map (TimedVolley.observe width)))
      (singleton cue) = singleton (seed.output.symm (if cue.val < 2 then 3 else 2)) := by
  rw [List.map_append, h]
  exact covered_recall_preserved seed (suffix.map (TimedVolley.observe width)) cue

end Research.RecruitedNetwork
