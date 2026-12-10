import Research.Model.RecruitedUniqueCover

/-! # Kontextabhängige Auswahl derselben überlappenden Eingabe -/

namespace Research.RecruitedContextualCover

open RecruitedUniqueCover (chooseForced)

variable {Payload Context : Type*} [DecidableEq Payload] [DecidableEq Context]

/-- Nutzreiz und verzögerter Kontext belegen disjunkte Quellkoordinaten. -/
def bindSources (payload : Finset Payload) (prefixes : Finset Context) :
    Finset (Payload ⊕ Context) :=
  payload.map (Function.Embedding.inl) ∪ prefixes.map (Function.Embedding.inr)

/-- Eine vollständige Stütze passt genau dann, wenn der Nutzreiz enthalten
und ihre Kontextquelle anwesend ist. -/
theorem eligible_in_context_iff {part payload : Finset Payload}
    {context : Context} {prefixes : Finset Context} :
    bindSources part {context} ⊆ bindSources payload prefixes ↔
      part ⊆ payload ∧ context ∈ prefixes := by
  constructor
  · intro included
    constructor
    · intro source belongs
      have h := included (x := Sum.inl source) (by simp [bindSources, belongs])
      simpa [bindSources] using h
    · have h := included (x := Sum.inr context) (by simp [bindSources])
      simpa [bindSources] using h
  · rintro ⟨parts, present⟩ source
    cases source with
    | inl input =>
      intro belongs
      have member : input ∈ part := by simpa [bindSources] using belongs
      have result := parts member
      simpa [bindSources] using result
    | inr cue =>
      have cueMem : Sum.inr cue ∈ bindSources payload prefixes ↔ cue ∈ prefixes := by
        simp [bindSources]
      intro belongs
      have same : cue = context := by simpa [bindSources] using belongs
      exact cueMem.mpr (same.symm ▸ present)

/-- Ohne Kontextquelle ist keine kontextgebundene Stütze vollständig. -/
theorem without_prefix_no_contextual_support (part payload : Finset Payload)
    (context : Context) :
    ¬ bindSources part {context} ⊆ bindSources payload (∅ : Finset Context) := by
  simp [eligible_in_context_iff]

/-- Ein verzögerter Präfix mit beschränktem Zeitversatz passt zusammen
mit dem gesamten Nutzreiz in das Koinzidenzfenster. -/
theorem jitter_fits_coincidence_window {start finish relay jitter width : ℤ}
    (ordered : start ≤ finish) (lower : start - jitter ≤ relay)
    (upper : relay ≤ start + jitter) (range : finish - start + jitter ≤ width) :
    max finish relay - min start relay ≤ width := by
  rcases le_total finish relay with upperBound | lowerBound <;>
    rcases le_total start relay with right | left
  · rw [max_eq_right upperBound, min_eq_left right]
    omega
  · rw [max_eq_right upperBound, min_eq_right left]
    omega
  · rw [max_eq_left lowerBound, min_eq_left right]
    omega
  · rw [max_eq_left lowerBound, min_eq_right left]
    omega

abbrev PayloadSource := Fin 3
abbrev PrefixSource := Fin 3
abbrev QualifiedCue := Finset (PayloadSource ⊕ PrefixSource)

private def pairAB : Finset PayloadSource := {0, 1}
private def pairBC : Finset PayloadSource := {1, 2}
private def pairAC : Finset PayloadSource := {0, 2}
private def joint : Finset PayloadSource := Finset.univ

private def aAB : QualifiedCue := bindSources pairAB {0}
private def aBC : QualifiedCue := bindSources pairBC {0}
private def bBC : QualifiedCue := bindSources pairBC {1}
private def bAC : QualifiedCue := bindSources pairAC {1}

private def exposures : List QualifiedCue := [aAB, aBC, bBC, bAC]

/-- Das reduzierte Modell speichert beobachtete Dreierstützen in
Erwerbsreihenfolge. Der Selektor erhält die gesamte gespeicherte Liste. -/
def acquire (stored : List QualifiedCue) (observed : QualifiedCue) : List QualifiedCue :=
  if observed.card = 3 ∧ observed ∉ stored then stored ++ [observed] else stored

def readJoint (stored : List QualifiedCue) (prefixes : Finset PrefixSource) :
    List QualifiedCue :=
  chooseForced (bindSources joint prefixes) stored

private def trained : List QualifiedCue := exposures.foldl acquire []

/-- Dieselben drei Nutzquellen lassen ohne Bindung mehrere minimale
Abdeckungen zu. Nach dem Erwerb liefert jeder einzelne Kontext eine
andere eindeutige Ausgabe für diese drei Quellen. -/
theorem context_refines_ambiguous_payload :
    chooseForced joint [pairAB, pairBC, pairBC, pairAC] = [] ∧
    readJoint trained {0} = [aAB, aBC] ∧ readJoint trained {1} = [bBC, bAC] := by
  decide

/-- Fehlender, ungesehener oder gleichzeitig konkurrierender Kontext
lässt die Ausgabe stumm. Ein Präfix allein genügt ebenfalls nicht. -/
theorem incomplete_or_competing_cues_are_silent :
    readJoint trained ∅ = [] ∧ readJoint trained {2} = [] ∧
    readJoint trained {0, 1} = [] ∧
    chooseForced (bindSources (∅ : Finset PayloadSource) ({0} : Finset PrefixSource))
      trained = [] ∧
    chooseForced (bindSources (∅ : Finset PayloadSource) ({1} : Finset PrefixSource))
      trained = [] := by
  decide

/-- Ein fester Ausleser allein vom Nutzreiz kann beide kontextabhängigen
Antworten desselben gelernten Zustands nicht reproduzieren. -/
theorem fixed_payload_readout_cannot_reproduce_both_contexts
    (read : Finset PayloadSource → List QualifiedCue) :
    ¬ (read joint = readJoint trained {0} ∧ read joint = readJoint trained {1}) := by
  rintro ⟨first, second⟩
  have different : readJoint trained {0} ≠ readJoint trained {1} := by decide
  exact different (first.symm.trans second)

end Research.RecruitedContextualCover
