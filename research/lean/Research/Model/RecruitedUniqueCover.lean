import Research.Goals

/-! # Eindeutige irredundante Abdeckung gelernter Eingangsgruppen -/

namespace Research.RecruitedUniqueCover

variable {Cell Source : Type*} [DecidableEq Cell] [DecidableEq Source]

/-- Jede beobachtete Quelle besitzt mindestens eine gewählte Stütze. -/
def Covers (seen : Finset Source) (supports : Cell → Finset Source) (chosen : Finset Cell) : Prop :=
  ∀ source ∈ seen, ∃ cell ∈ chosen, source ∈ supports cell

/-- Ein Kandidat ist erforderlich, sobald mindestens eine seiner Quellen
von keinem anderen zulässigen Kandidaten abgedeckt wird. -/
noncomputable def forcedCover (seen : Finset Source) (supports : Cell → Finset Source)
    (eligible : Finset Cell) : Finset Cell :=
  eligible.filter fun cell => ∃ source ∈ seen, source ∈ supports cell ∧
    ∀ other ∈ eligible, source ∈ supports other → other = cell

/-- Eine irredundante Abdeckung besitzt keine echte Teilmenge, die
weiterhin alle beobachteten Quellen abdeckt. -/
def IrredundantCover (seen : Finset Source) (supports : Cell → Finset Source)
    (eligible chosen : Finset Cell) : Prop :=
  chosen ⊆ eligible ∧ Covers seen supports chosen ∧
    ∀ part ⊂ chosen, ¬ Covers seen supports part

/-- In einer Zählung verschiedener Kandidaten entspricht eine exklusive
Quelle genau dem Zählerstand eins bei ihrem Kandidaten. -/
theorem private_source_iff_one_candidate {supports : Cell → Finset Source}
    {eligible : Finset Cell} {cell : Cell} {source : Source}
    (member : cell ∈ eligible) (supported : source ∈ supports cell) :
    (∀ other ∈ eligible, source ∈ supports other → other = cell) ↔
      (eligible.filter (fun other => source ∈ supports other)).card = 1 := by
  constructor
  · intro exclusive
    have chosen : eligible.filter (fun other => source ∈ supports other) = {cell} := by
      ext other
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => exclusive other h.1 h.2, fun eq => eq.symm ▸ ⟨member, supported⟩⟩
    rw [chosen, Finset.card_singleton]
  · intro count other hother hs
    obtain ⟨owner, singleton⟩ := Finset.card_eq_one.mp count
    have hcell : cell ∈ eligible.filter (fun owner => source ∈ supports owner) :=
      Finset.mem_filter.mpr ⟨member, supported⟩
    have hcand : other ∈ eligible.filter (fun owner => source ∈ supports owner) :=
      Finset.mem_filter.mpr ⟨hother, hs⟩
    rw [singleton, Finset.mem_singleton] at hcell hcand
    exact hcand.trans hcell.symm

theorem forced_cell_in_every_cover {seen : Finset Source} {supports : Cell → Finset Source}
    {eligible chosen : Finset Cell} (within : chosen ⊆ eligible)
    (complete : Covers seen supports chosen) :
    forcedCover seen supports eligible ⊆ chosen := by
  intro cell forced
  obtain ⟨_, source, hseen, _, privateSource⟩ := Finset.mem_filter.mp forced
  obtain ⟨owner, belongs, support⟩ := complete source hseen
  rw [← privateSource owner (within belongs) support]
  exact belongs

omit [DecidableEq Cell] [DecidableEq Source] in
private theorem finite_irredundant_cover {seen : Finset Source} {supports : Cell → Finset Source}
    (available : Finset Cell) (complete : Covers seen supports available) :
    ∃ chosen, IrredundantCover seen supports available chosen := by
  classical
  induction available using Finset.strongInductionOn
  rename_i current ih
  by_cases h : ∃ part ⊂ current, Covers seen supports part
  · obtain ⟨part, smaller, covers⟩ := h
    obtain ⟨chosen, subset, covers, minimal⟩ := ih part smaller covers
    exact ⟨chosen, subset.trans smaller.subset, covers, minimal⟩
  · exact ⟨current, Finset.Subset.refl _, complete, fun part smaller covers =>
      h ⟨part, smaller, covers⟩⟩

private theorem without_optional_cell_covers {seen : Finset Source}
    {supports : Cell → Finset Source} {eligible : Finset Cell} {cell : Cell}
    (member : cell ∈ eligible) (complete : Covers seen supports eligible)
    (optional : cell ∉ forcedCover seen supports eligible) :
    Covers seen supports (eligible.erase cell) := by
  classical
  intro source hseen
  obtain ⟨owner, belongs, support⟩ := complete source hseen
  by_cases different : owner ≠ cell
  · exact ⟨owner, Finset.mem_erase.mpr ⟨different, belongs⟩, support⟩
  · have equal : owner = cell := by simpa using different
    subst owner
    by_contra absent
    apply optional
    refine Finset.mem_filter.mpr ⟨member, source, hseen, support, ?_⟩
    intro other hother hs
    by_contra different
    exact absent ⟨other, Finset.mem_erase.mpr ⟨different, hother⟩, hs⟩

/-- Ist die Vereinigung der erzwungenen Kandidaten vollständig, bilden
sie selbst die einzige irredundante Abdeckung. -/
theorem forced_cover_is_unique_irredundant {seen : Finset Source} {supports : Cell → Finset Source}
    {eligible : Finset Cell} (complete : Covers seen supports (forcedCover seen supports eligible)) :
    ∃! chosen, IrredundantCover seen supports eligible chosen := by
  have within : forcedCover seen supports eligible ⊆ eligible := Finset.filter_subset _ _
  refine ⟨forcedCover seen supports eligible, ⟨within, complete, ?_⟩, ?_⟩
  · intro part smaller covered
    exact smaller.not_subset (forced_cell_in_every_cover (smaller.subset.trans within) covered)
  · intro other minimal
    have forcedWithin := forced_cell_in_every_cover minimal.1 minimal.2.1
    by_contra different
    exact minimal.2.2 _ (Finset.ssubset_iff_subset_ne.mpr ⟨forcedWithin, Ne.symm different⟩)
      complete

/-- Eindeutigkeit der irredundanten Abdeckung lässt sich über die
Vollständigkeit der erzwungenen Kandidaten entscheiden. -/
theorem unique_irredundant_iff_forced_cover (seen : Finset Source)
    (supports : Cell → Finset Source) (eligible : Finset Cell) :
    (∃! chosen, IrredundantCover seen supports eligible chosen) ↔
      Covers seen supports (forcedCover seen supports eligible) := by
  classical
  refine ⟨?_, forced_cover_is_unique_irredundant⟩
  rintro ⟨chosen, minimal, unique⟩
  have complete : Covers seen supports eligible := by
    intro source hseen
    obtain ⟨cell, hcell, hsource⟩ := minimal.2.1 source hseen
    exact ⟨cell, minimal.1 hcell, hsource⟩
  intro source hseen
  obtain ⟨cell, hcell, hsource⟩ := minimal.2.1 source hseen
  refine ⟨cell, ?_, hsource⟩
  by_contra optional
  have reduced := without_optional_cell_covers (minimal.1 hcell) complete optional
  obtain ⟨other, subset, covered, minimalOther⟩ :=
    finite_irredundant_cover (eligible.erase cell) reduced
  have same := unique other ⟨subset.trans (Finset.erase_subset _ _), covered, minimalOther⟩
  exact Finset.notMem_erase cell eligible (subset (same.symm ▸ hcell))

/-- Berechenbare Form des lokalen Auswahlverfahrens für eine Liste
bereits beobachtbarer Kandidatenstützen. -/
def chooseForced {Source : Type*} [DecidableEq Source] (seen : Finset Source)
    (stored : List (Finset Source)) : List (Finset Source) :=
  let eligible := stored.filter (fun group => decide (group.Nonempty ∧ group ⊆ seen))
  let chosen := eligible.filter fun group =>
    decide (∃ source ∈ group, eligible.countP (fun other => decide (source ∈ other)) = 1)
  if chosen.foldl (· ∪ ·) ∅ = seen then chosen else []

private abbrev Cue := Finset (Fin 3)
private def first : Cue := {0, 1}
private def second : Cue := {1, 2}
private def third : Cue := {0, 2}
private def whole : Cue := Finset.univ

/-- Zwei überlappende Paarstützen werden gemeinsam ausgewählt.
Die dritte Paarstütze macht dieselbe Eingabe mehrdeutig. -/
theorem shared_source_selection :
    chooseForced whole [first, second] = [first, second] ∧
      chooseForced whole [first, second, third] = [] := by
  decide

/-- Bei der Viererkette decken die äußeren Kontakte die Eingabe
eindeutig ab. Der mittlere Kandidat ist entbehrlich. -/
theorem redundant_bridge_is_omitted :
    chooseForced (Finset.univ : Finset (Fin 4)) [{1, 2}, {0, 1}, {2, 3}] =
      [{0, 1}, {2, 3}] := by
  decide

private def selected (known : List Cue) (cue : Cue) : List Cue :=
  chooseForced (cue ∩ known.foldl (· ∪ ·) ∅) known

private def store (known : List Cue) (cue : Cue) : List Cue :=
  if cue.card = 2 ∧ cue ∉ known ∧ known.length < 2 then known ++ [cue]
  else known

private def sourceMass (known : List Cue) (source : Fin 3) : ℕ :=
  known.countP (fun support => decide (source ∈ support))

private def firstMotor (known : List Cue) (cue : Cue) : ℕ :=
  if known.head?.any (fun support => decide (support ∈ selected known cue)) then 1 else 0

/-- Die Quelle mit Index eins liegt in beiden gelernten Teilreizen.
Die beiden übrigen Quellen wachsen zu getrennten Stützen heran. -/
abbrev overlappingSystem : System Cue where
  State := List Cue × ℕ
  initial := ([], 0)
  advance st cue := (store st.1 cue, (selected st.1 cue).length)
  reading cue := cue.card
  respond st cue := firstMotor st.1 cue
  memory st channel := if h : channel < 3 then sourceMass st.1 ⟨channel, h⟩ else 0
  readout st := st.2

private theorem scalar_response_from_parts :
    overlappingSystem.readout (overlappingSystem.run [first, second, whole]) = 2 ∧
      overlappingSystem.readout (overlappingSystem.run [first, whole]) = 1 ∧
      overlappingSystem.readout (overlappingSystem.run [second, whole]) = 1 := by
  change ((selected [first, second] whole).length : ℝ) = 2 ∧
    ((selected [first] whole).length : ℝ) = 1 ∧ ((selected [second] whole).length : ℝ) = 1
  constructor
  · exact_mod_cast (show (selected [first, second] whole).length = 2 by decide)
  constructor
  · exact_mod_cast (show (selected [first] whole).length = 1 by decide)
  · exact_mod_cast (show (selected [second] whole).length = 1 by decide)

/-- Das reduzierte lokal lernende System erfüllt G7 mit Fehler null
und Trennmarge eins für zwei Reize mit gemeinsamer Eingangsquelle. -/
theorem g7_overlapping_volleys : G7 overlappingSystem 0 1 := by
  refine ⟨by norm_num, by norm_num, ⟨⟨[first], [second], [whole], 0, 2,
    by simp, by simp, by decide, ?_, ?_, ?_, first, second, by decide, ?_⟩⟩⟩
  · change |(sourceMass [first] 0 : ℝ) - (sourceMass [] 0 : ℝ)| ≥ 1
    rw [show sourceMass [first] 0 = 1 by decide, show sourceMass [] 0 = 0 by decide]
    norm_num
  · change |(sourceMass [second] 2 : ℝ) - (sourceMass [] 2 : ℝ)| ≥ 1
    rw [show sourceMass [second] 2 = 1 by decide, show sourceMass [] 2 = 0 by decide]
    norm_num
  · change |overlappingSystem.readout (overlappingSystem.run [first, second, whole]) -
      (overlappingSystem.readout (overlappingSystem.run [first, whole]) +
        overlappingSystem.readout (overlappingSystem.run [second, whole]))| ≤ 0
    rw [scalar_response_from_parts.1, scalar_response_from_parts.2.1, scalar_response_from_parts.2.2]
    norm_num
  · refine ⟨overlappingSystem.run [first, second], overlappingSystem.reachable_run _, ?_⟩
    change |(firstMotor [first, second] first : ℝ) -
      (firstMotor [first, second] second : ℝ)| ≥ 1
    rw [show firstMotor [first, second] first = 1 by decide,
      show firstMotor [first, second] second = 0 by decide]
    norm_num

end Research.RecruitedUniqueCover
