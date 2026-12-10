import Research.Model.RecruitedSaturatedCover

/-! # Gemeinsame Stornierung und Zerlegung unabhängiger lokaler Pools -/

namespace Research.RecruitedPoolScaling

section Queue

variable {Key Event : Type*} [DecidableEq Key]

/-- Eine Ereignisfolge behält ihre vorhandene Zeit- und Einfügereihenfolge.
Nur Ereignisse mit einer abgelösten Kontakt-ID werden herausgefiltert. -/
def cancelBatch (arrival : Event → Option Key) (removed : List Key) (queue : List Event) :
    List Event :=
  queue.filter fun event => !(arrival event).any removed.contains

def cancelOne (arrival : Event → Option Key) (removed : Key) (queue : List Event) :
    List Event :=
  queue.filter fun event => !(arrival event).any (· == removed)

/-- Sammelstornierung lässt genau dieselben Ereignisse in derselben
Reihenfolge übrig wie ein Durchlauf pro abgelöstem Kontakt. -/
theorem batch_equals_individual (arrival : Event → Option Key)
    (removed : List Key) (queue : List Event) :
    cancelBatch arrival removed queue = removed.foldl (fun pending key =>
      cancelOne arrival key pending) queue := by
  induction removed generalizing queue with
  | nil =>
    unfold cancelBatch
    simp only [List.foldl_nil]
    induction queue with
    | nil => rfl
    | cons event rest ih =>
      cases h : arrival event <;> simp [h, ih]
  | cons key rest ih =>
    rw [List.foldl_cons, ← ih]
    unfold cancelBatch cancelOne
    rw [List.filter_filter]
    congr 1
    funext event
    cases h : arrival event with
    | none => simp
    | some id =>
      simp only [Option.any_some, List.contains_cons]
      cases first : (id == key) <;> cases later : rest.contains id <;>
        simp_all [BEq.comm]

/-- Ein fremdes Ereignis übersteht jede gemeinsame Stornierung.
Dazu gehören externe Reize und lokale Taktgrenzen. -/
theorem external_event_is_retained (arrival : Event → Option Key)
    (removed : List Key) (queue : List Event) {event : Event}
    (present : event ∈ queue) (external : arrival event = none) :
    event ∈ cancelBatch arrival removed queue := by
  exact List.mem_filter.mpr ⟨present, by simp [external]⟩

/-- Künftige Ankünfte über erhaltene Kontakte bleiben unverändert in
der Ergebnisfolge. -/
theorem untouched_arrival_is_retained (arrival : Event → Option Key)
    (removed : List Key) (queue : List Event) {event : Event} {id : Key}
    (present : event ∈ queue) (incoming : arrival event = some id) (live : id ∉ removed) :
    event ∈ cancelBatch arrival removed queue := by
  exact List.mem_filter.mpr ⟨present, by simp [incoming, live]⟩

/-- Die resultierende Ereignisfolge ist eine Teilfolge der alten. -/
theorem cancellation_preserves_queue_order (arrival : Event → Option Key)
    (removed : List Key) (queue : List Event) :
    (cancelBatch arrival removed queue).Sublist queue := by
  exact List.filter_sublist

end Queue

section Domains

variable {Domain State Stimulus : Type*} [DecidableEq Domain]

/-- Ein Ereignis ändert nur den Zustand seines eigenen lokalen Pools. -/
def stepDomain (step : State → Stimulus → State) (state : Domain → State)
    (event : Domain × Stimulus) : Domain → State :=
  fun active => if active = event.1 then step (state active) event.2 else state active

def domainInputs (active : Domain) (stream : List (Domain × Stimulus)) : List Stimulus :=
  stream.filterMap fun event => if active = event.1 then some event.2 else none

/-- Ein Pool erlebt genau seine lokale Teilfolge. Andere Pools dürfen
beliebig zwischen diesen Ereignissen eingeschoben sein. -/
theorem run_projects_to_each_domain (step : State → Stimulus → State)
    (initial : Domain → State) (stream : List (Domain × Stimulus)) (active : Domain) :
    (stream.foldl (stepDomain step) initial) active =
      (domainInputs active stream).foldl step (initial active) := by
  induction stream generalizing initial with
  | nil => rfl
  | cons event stream ih =>
    rw [List.foldl_cons, ih]
    by_cases withinDomain : active = event.1 <;> simp [domainInputs, stepDomain, withinDomain]

/-- Folgen mit identischer Projektion pro Pool ergeben denselben
Endzustand, auch wenn ihre globale Einfügereihenfolge verschieden ist. -/
theorem equal_local_streams_give_equal_state (step : State → Stimulus → State)
    (initial : Domain → State) (first second : List (Domain × Stimulus))
    (withinDomain : ∀ active, domainInputs active first = domainInputs active second) :
    first.foldl (stepDomain step) initial = second.foldl (stepDomain step) initial := by
  funext active
  rw [run_projects_to_each_domain, run_projects_to_each_domain, withinDomain active]

end Domains

end Research.RecruitedPoolScaling
