import Research.Model.RecruitedDevelopment

/-! # Eingangsgrad für den eigenständigen Ausschluss ähnlicher Reize -/

namespace Research.RecruitedNetwork

private def twoSources (shared other : Fin src) : Signal src :=
  fun j => decide (j = shared ∨ j = other)

/-- Eine beobachtete positive Afferenz würde den Zweierreiz allein
erkennen, wenn der zweite Eingang keine Ankunft melden könnte. -/
theorem pair_veto_requires_observation {w : Synapses src dst}
    {visibility : Afferents src dst} {cell : Fin dst} {shared other : Fin src}
    (hweight : 0 < w cell shared) (hvisible : visibility cell shared = true)
    (hreject : ¬ Recognizes .covered w
      (visibleInput visibility (twoSources shared other) cell) cell) :
    visibility cell other = true := by
  by_contra hmissing
  apply hreject
  constructor
  · exact ⟨shared, hweight, by simp [visibleInput, twoSources, hvisible]⟩
  · intro source hsource
    simp only [visibleInput, twoSources, Bool.and_eq_true, decide_eq_true_eq] at hsource
    rcases hsource.1 with rfl | rfl
    · exact hweight
    · exact (hmissing hsource.2).elim

/-- Eine Zelle, die einen inneren Mischreiz über zwei positive Afferenzen
erkennt und seine vier überlappenden Nachbarn selbst ausschließt, braucht
sechs sichtbare Eingänge. Zwei der Nachbarn sind die ursprünglichen Paare,
zwei sind die benachbarten Mischreize. `source` wählt sechs verschiedene
Eingänge eines beliebig großen Netzes aus. -/
theorem interior_mixture_requires_six_afferents
    (w : Synapses src dst) (visibility : Afferents src dst) (cell : Fin dst)
    (source : Fin 6 ↪ Fin src)
    (hleft : 0 < w cell (source 2)) (hright : 0 < w cell (source 3))
    (visibleLeft : visibility cell (source 2) = true)
    (visibleRight : visibility cell (source 3) = true)
    (rejectLeftOld : ¬ Recognizes .covered w
      (visibleInput visibility (twoSources (source 2) (source 1)) cell) cell)
    (rejectRightOld : ¬ Recognizes .covered w
      (visibleInput visibility (twoSources (source 3) (source 4)) cell) cell)
    (rejectLeftNeighbor : ¬ Recognizes .covered w
      (visibleInput visibility (twoSources (source 2) (source 0)) cell) cell)
    (rejectRightNeighbor : ¬ Recognizes .covered w
      (visibleInput visibility (twoSources (source 3) (source 5)) cell) cell) :
    6 ≤ (Finset.univ.filter fun j => visibility cell j).card := by
  have h0 := pair_veto_requires_observation hleft visibleLeft rejectLeftNeighbor
  have h1 := pair_veto_requires_observation hleft visibleLeft rejectLeftOld
  have h4 := pair_veto_requires_observation hright visibleRight rejectRightOld
  have h5 := pair_veto_requires_observation hright visibleRight rejectRightNeighbor
  have included : Finset.univ.map source ⊆ Finset.univ.filter (fun j => visibility cell j) := by
    intro j hj
    obtain ⟨index, _, rfl⟩ := Finset.mem_map.mp hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases index <;> assumption
  simpa using Finset.card_le_card included

end Research.RecruitedNetwork
