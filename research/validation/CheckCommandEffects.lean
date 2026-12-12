import Research.Model.Grounding

/-! E7. Reproducing physical keys and identifying their visible effect.

An external test can reset to an empty prompt in a chosen directory before
each probe. A probe specifies a directory and an entire key trace. We even
grant the observer all past probes, adaptive choice of the next one and
exact access to the resulting frame sequence. This is a mathematical test
family, with no such input or command interface supplied to a learner.

Only a complete listing reveals a directory-dependent sequence in this
family. Other observations, including key echoes and a fixed prompt, are
determined by the probe history. The directory contents may vary separately.
Real previews, other informative commands or constraints on the contents
can invalidate this model. No claim is made about a particular guest.
-/
namespace Research.CommandEffects
open Finset Grounding

inductive Key | l | s | enter deriving DecidableEq
open Key

abbrev Probe (Dir : Type) := Dir × List Key
abbrev View (Dir Frames : Type) := List (Probe Dir) × Option Frames

variable {Dir Frames S : Type}

def listing (p : Probe Dir) : Option Dir :=
  if p.2 = [l, s, enter] then some p.1 else none

def screen (world : Dir → Frames) (history : List (Probe Dir)) : View Dir Frames :=
  (history, (history.getLast?.bind listing).map world)

-- Repeating the two isolated pairs never issues the complete probe.
example (d : Dir) : listing (d, [l, s]) = none ∧ listing (d, [s, enter]) = none ∧
    listing (d, [l, s, enter]) = some d := by simp [listing]

variable (step : S → View Dir Frames → S × Probe Dir) (initial : S) (n : ℕ)

/-- The update at n+1 consumes the nth reply. Its own output has no reply
yet. State includes the coupled random bits and any learning so far. -/
def record (world : Dir → Frames) := dialogue step initial (screen world) (n+1)

private theorem revealing {world alt : Dir → Frames} {d : Dir}
    (outside : ∀ q, q ≠ d → world q = alt q) {history : List (Probe Dir)}
    (diff : screen world history ≠ screen alt history) :
    history.getLast?.bind listing = some d := by
  unfold screen at diff
  cases h : history.getLast?.bind listing with
  | none => exact (diff (by rw [h]; rfl)).elim
  | some q =>
    by_cases same : q = d
    · rw [same]
    · exact (diff (by rw [h]; simp [outside q same])).elim

variable [DecidableEq Dir]

/-- Count distinct complete probes whose replies have reached the observer. -/
def covered (world : Dir → Frames) :=
  ((range n).image fun i =>
    (dialogue step initial (screen world) (i+1)).2.getLast?.bind listing).erase none

theorem budget (world : Dir → Frames) : #(covered step initial n world) ≤ n := by
  exact (card_le_card (erase_subset _ _)).trans (card_image_le.trans (card_range _).le)

/-- Changing just one directory leaves the entire adaptive record intact
unless its listing was observed on the original path. -/
theorem witness {world alt : Dir → Frames} {d : Dir}
    (outside : ∀ q, q ≠ d → world q = alt q)
    (diff : record step initial n world ≠ record step initial n alt) :
    some d ∈ covered step initial n world := by
  obtain ⟨i, hi, _, sensed⟩ := prefix_witness step initial (screen world) (screen alt) (n+1) diff
  have seen := revealing outside sensed
  cases i with
  | zero => simp [dialogue] at seen
  | succ i => exact mem_erase.mpr ⟨by simp, mem_image.mpr ⟨i, mem_range.mpr (by omega), seen⟩⟩

/-- First execution after any amount of fragment practice. If one arm
produces the command, both do. The differing reply arrives afterwards. -/
theorem first_listing {world alt : Dir → Frames} {d : Dir}
    (outside : ∀ q, q ≠ d → world q = alt q) (changed : world d ≠ alt d)
    (fresh : some d ∉ covered step initial n world)
    (issued : (record step initial n world).2.getLast?.bind listing = some d) :
    record step initial n world = record step initial n alt ∧
      screen world (record step initial n world).2 ≠ screen alt (record step initial n alt).2 := by
  have same := not_ne_iff.mp (fun diff => fresh (witness step initial n outside diff))
  refine ⟨same, ?_⟩
  rw [← same, screen, screen, issued]
  simpa using changed

/-- Even a predictor given every probe needs an observed reply in each
directory to guarantee all exact forecasts across independent contents. -/
theorem forecast [Nontrivial Frames] (read : S × List (Probe Dir) → Dir → Frames)
    (correct : ∀ world d, read (record step initial n world) d = world d)
    (world : Dir → Frames) (d : Dir) : some d ∈ covered step initial n world := by
  obtain ⟨other, ne⟩ := exists_ne (world d)
  let alt (q : Dir) := if q = d then other else world q
  apply witness step initial n (alt := alt) (fun q h => by simp [alt, h])
  intro same
  have eq := (correct world d).symm.trans ((congrArg (fun r => read r d) same).trans (correct alt d))
  exact ne (by simpa [alt] using eq.symm)

/-- Inverse task. Exactly one directory yields the requested sequence.
A selector must choose a final probe producing it, without seeing that
probe's reply. On the auxiliary all-blank path, at most one candidate
can remain untested. Success on the all-blank path is never required. -/
theorem inverse (blank target : Frames) (distinct : blank ≠ target)
    (pick : S × List (Probe Dir) → Probe Dir) (dirs : Finset Dir)
    (correct : ∀ d ∈ dirs,
      let world := fun q => if q = d then target else blank
      (listing (pick (record step initial n world))).map world = some target) :
    #dirs ≤ #(covered step initial n (fun _ => blank)) + 1 := by
  let base : Dir → Frames := fun _ => blank
  let last := listing (pick (record step initial n base))
  have sub : dirs.image some ⊆ insert last (covered step initial n base) := by
    intro result h
    obtain ⟨d, hd, rfl⟩ := mem_image.mp h
    let world (q : Dir) := if q = d then target else blank
    by_cases same : record step initial n base = record step initial n world
    · have success : last.map world = some target := by
        unfold last
        rw [same]
        exact correct d hd
      apply mem_insert.mpr
      left
      cases hlast : last with
      | none => simp [hlast] at success
      | some q =>
        by_cases eq : q = d
        · rw [eq]
        · simp [hlast, world, eq, distinct] at success
    · exact mem_insert_of_mem (witness step initial n (d := d)
        (fun q hq => by simp [base, world, hq]) same)
  rw [← card_image_of_injective dirs (Option.some_injective Dir)]
  exact (card_le_card sub).trans (card_insert_le _ _)

end Research.CommandEffects
