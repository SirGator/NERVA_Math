import Research.Goals

/-! # Rekombination vollständiger gelernter Eingangsgruppen -/

namespace Research.RecruitedRecombination

variable {Source : Type*} [DecidableEq Source]

/-- Eine Prioritätenliste belegt Quellen nacheinander. Eine Gruppe ist
wählbar, wenn sie vollständig beobachtet und bisher unbelegt ist. -/
def register (seen : Finset Source) (state : Finset Source × ℕ)
    (support : Finset Source) : Finset Source × ℕ :=
  if support.Nonempty ∧ support ⊆ seen ∧ Disjoint state.1 support then
    (state.1 ∪ support, state.2 + 1)
  else state

/-- Der Pool gibt die Zahl der gleichzeitig aktiven Gruppen aus, wenn
sie die gesamte beobachtete Eingabe abdecken. -/
def poolCount (seen : Finset Source) (supports : List (Finset Source)) : ℕ :=
  let state := supports.foldl (register seen) (∅, 0)
  if state.1 = seen then state.2 else 0

/-- Zwei nichtleere, disjunkte Stützen liefern bei gemeinsamem Abruf
genau zwei Antworten. -/
theorem two_disjoint_supports_activate_both {a b : Finset Source}
    (ha : a.Nonempty) (hb : b.Nonempty) (hd : Disjoint a b) :
    poolCount (a ∪ b) [a, b] = 2 := by
  have haUnion : a ⊆ a ∪ b := Finset.subset_union_left
  have hbUnion : b ⊆ a ∪ b := Finset.subset_union_right
  simp [poolCount, register, ha, hb, hd, haUnion, hbUnion]

/-- Ein unvollständiges zweites Signal lässt eine beobachtete Quelle
unbelegt. Die Entscheidung gibt dann keine Teilkombination aus. -/
theorem uncovered_source_rejects_combination {a b : Finset Source} {s : Source}
    (ha : a.Nonempty) (hs : s ∉ a) (hpartial : ¬ b ⊆ a ∪ {s}) :
    poolCount (a ∪ {s}) [a, b] = 0 := by
  have haUnion : a ⊆ insert s a := Finset.subset_insert s a
  have incomplete : ¬ b ⊆ insert s a := by simpa using hpartial
  have different : a ≠ insert s a := by
    intro eq
    exact hs (eq ▸ (by simp : s ∈ insert s a))
  simp [poolCount, register, ha, haUnion, incomplete, different]

/-- Ein Ausgang mit höchstens einer aktiven Zelle verfehlt die Summe
zweier Einzelantworten um mindestens eine Aktivitätseinheit. -/
theorem single_winner_cannot_sum {combined : ℝ} (h : combined ≤ 1) :
    |combined - (1 + 1)| ≥ 1 := by
  rw [abs_of_nonpos (by linarith)]
  linarith

private abbrev Cue := Finset (Fin 4)

private def firstPair : Cue := {0, 1}
private def secondPair : Cue := {2, 3}
private def wholeVolley : Cue := Finset.univ

/-- Überlappende ältere Stütze kann eine zulässige Zerlegung verdecken.
Die Prioritätenregel durchsucht keine alternativen Zerlegungen. -/
theorem greedy_overlap_counterexample :
    poolCount (Source := Fin 4) wholeVolley [{0, 2}, firstPair, secondPair] = 0 ∧
      poolCount (Source := Fin 4) wholeVolley [firstPair, secondPair] = 2 := by
  decide

private def visibleCount (stored : List Cue) (cue : Cue) : ℕ :=
  let visible := cue ∩ stored.foldl (· ∪ ·) ∅
  poolCount visible stored

private def allocate (stored : List Cue) (cue : Cue) : List Cue :=
  if cue.card = 2 ∧ cue ∉ stored ∧ stored.length < 2 then stored ++ [cue]
  else stored

/-- Reduziertes Lernmodell eines Pools mit zwei freien Speicherplätzen.
Isolierte Zweierreize belegen Plätze nach Ankunft. Die Ausgabe zählt
die durch die Eingabe aktivierten, vollständig gestützten Gruppen. -/
abbrev recombiningSystem : System Cue where
  State := List Cue × ℕ
  initial := ([], 0)
  advance st cue := (allocate st.1 cue, visibleCount st.1 cue)
  reading cue := cue.card
  respond st cue := visibleCount st.1 cue
  memory st channel :=
    if h : channel < 4 then (st.1.countP (fun support => ⟨channel, h⟩ ∈ support) : ℝ)
    else 0
  readout st := st.2

private theorem g7_from_exact {Obs : Type} (system : System Obs)
    (envA envB combo : List Obs) (kA kB : Channel) (a b : Obs)
    (ha : envA ≠ []) (hb : envB ≠ []) (hk : kA ≠ kB) (hab : a ≠ b)
    (hmemA : system.memory (system.run envA) kA = 1)
    (hmemB : system.memory (system.run envB) kB = 1)
    (hinitA : system.memory system.initial kA = 0)
    (hinitB : system.memory system.initial kB = 0)
    (hleft : system.readout (system.run (envA ++ combo)) = 1)
    (hright : system.readout (system.run (envB ++ combo)) = 1)
    (hcombined : system.readout (system.run (envA ++ envB ++ combo)) = 2)
    (hsep : system.Separates a b 1) : G7 system 0 1 := by
  refine ⟨by norm_num, by norm_num, ⟨⟨envA, envB, combo, kA, kB, ha, hb, hk,
    ?_, ?_, ?_, a, b, hab, hsep⟩⟩⟩
  · rw [hmemA, hinitA]
    norm_num
  · rw [hmemB, hinitB]
    norm_num
  · rw [hcombined, hleft, hright]
    norm_num

/-- Der nie eingeprägte Vollreiz liest beide separat entstandenen
Stützen aus. Beide Speicherbeiträge und die Trennmarge betragen eins. -/
theorem g7_disjoint_volleys : G7 recombiningSystem 0 1 := by
  apply g7_from_exact recombiningSystem [firstPair] [secondPair] [wholeVolley] 0 2 firstPair secondPair
  · simp
  · simp
  · decide
  · decide
  · change (([firstPair].countP (fun cue => (0 : Fin 4) ∈ cue) : ℕ) : ℝ) = 1
    norm_num [firstPair]
  · change (([secondPair].countP (fun cue => (2 : Fin 4) ∈ cue) : ℕ) : ℝ) = 1
    norm_num [secondPair]
  · rfl
  · rfl
  · have h : visibleCount [firstPair] wholeVolley = 1 := by decide
    change (visibleCount [firstPair] wholeVolley : ℝ) = 1
    exact_mod_cast h
  · have h : visibleCount [secondPair] wholeVolley = 1 := by decide
    change (visibleCount [secondPair] wholeVolley : ℝ) = 1
    exact_mod_cast h
  · have h : visibleCount [firstPair, secondPair] wholeVolley = 2 := by decide
    change (visibleCount [firstPair, secondPair] wholeVolley : ℝ) = 2
    exact_mod_cast h
  · let st := recombiningSystem.run [firstPair]
    refine ⟨st, recombiningSystem.reachable_run _, ?_⟩
    have hfirst : visibleCount [firstPair] firstPair = 1 := by decide
    have hsecond : visibleCount [firstPair] secondPair = 0 := by decide
    change |(visibleCount [firstPair] firstPair : ℝ) - (visibleCount [firstPair] secondPair : ℝ)| ≥ 1
    rw [hfirst, hsecond]
    norm_num

end Research.RecruitedRecombination
