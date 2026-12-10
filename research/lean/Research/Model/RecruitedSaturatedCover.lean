import Research.Model.RecruitedContinualCover

/-! # Selektiver Austausch bei vollständig belegten Pools -/

namespace Research.RecruitedSaturatedCover

open RecruitedUniqueCover (chooseForced)
open RecruitedContextualCover (PrefixSource bindSources)

variable {Source : Type*} [DecidableEq Source]

/-- Zwei Stützen unterscheiden sich durch genau einen Austausch. -/
def OneExchange (old proposed : Finset Source) : Prop :=
  (old \ proposed).card = 1 ∧ (proposed \ old).card = 1

instance (old proposed : Finset Source) : Decidable (OneExchange old proposed) :=
  inferInstanceAs (Decidable ((old \ proposed).card = 1 ∧ (proposed \ old).card = 1))

/-- Ein freier Zielplatz ist entbehrlich, wenn genau eine alte Stütze
eine Quelle verliert und genau eine andere aufnimmt. -/
theorem one_exchange_preserves_degree {old proposed : Finset Source}
    (exchange : OneExchange old proposed) : old.card = proposed.card := by
  have before := Finset.card_sdiff_add_card_inter old proposed
  have after := Finset.card_sdiff_add_card_inter proposed old
  rw [exchange.1] at before
  rw [exchange.2, Finset.inter_comm proposed old] at after
  exact before.symm.trans after

/-- Nur eindeutig passende Kandidaten dürfen einen belegten Platz
beanspruchen. Die Liste führt die belegten Plätze in Poolreihenfolge. -/
def eligible (known : List (Finset Source)) (cue : Finset Source) :
    List (Finset Source) :=
  known.filter fun candidate => decide (OneExchange candidate cue)

def chooseExchange (known : List (Finset Source)) (cue : Finset Source) :
    Option (Finset Source) :=
  match eligible known cue with
  | [candidate] => some candidate
  | _ => none

inductive LocalObservation (Source : Type*)
  | incumbent
  | challenger (source : Source)
  | ambiguous
  | unrelated

/-- Der Zähler gehört zum jeweiligen abwesenden Kontakt und zur neuen
Quelle. Rückkehr oder Mehrdeutigkeit löschen die offene Evidenz. -/
def observe (pending : Option (Source × ℕ)) (observation : LocalObservation Source) :
    Option (Source × ℕ) :=
  match observation with
  | .unrelated => pending
  | .incumbent | .ambiguous => none
  | .challenger source =>
    let previous := pending.filter fun former => decide (former.1 = source)
    some (source, previous.map (·.2 + 1) |>.getD 1)

/-- Wiederholte gleichartige Evidenz erreicht jede endliche
Bestätigungsschwelle, sofern der alte Reiz ausbleibt. -/
theorem matching_windows_accumulate (source : Source) (count windows : ℕ) :
    (List.replicate windows (LocalObservation.challenger source)).foldl observe
      (some (source, count)) = some (source, count + windows) := by
  induction windows generalizing count with
  | zero => simp
  | succ windows ih =>
    rw [List.replicate_succ, List.foldl_cons]
    simp only [observe, Option.filter_some, decide_true, ite_true, Option.map_some,
      Option.getD_some]
    rw [ih]
    congr 2
    omega

/-- Nach der Rückkehr des alten Reizes zählen die früheren Ausreißer
nicht mehr. Zwei neue Beobachtungen liefern genau Evidenz zwei. -/
theorem incumbent_resets_outlier (source : Source) (count : ℕ) :
    ([.incumbent, .challenger source, .unrelated, .challenger source] :
      List (LocalObservation Source)).foldl observe (some (source, count)) =
        some (source, 2) := by
  simp [observe, List.foldl_cons, Option.filter_some]

private abbrev Input := Finset (Fin 5 ⊕ PrefixSource)
private def cue (sources : Finset (Fin 5)) (context : PrefixSource) : Input :=
  bindSources sources {context}
private def first : Input := cue {0, 1} 0
private def second : Input := cue {1, 2} 0
private def stableB : Input := cue {1, 2} 1
private def oldB : Input := cue {0, 3} 1
private def newB : Input := cue {0, 4} 1
private def stored : List Input := [first, second, stableB, oldB]
private def updated : List Input := stored.set 3 newB

/-- In beiden Richtungen besitzt der neue Reiz genau einen
Austauschkandidaten. Die übrigen drei Plätze bleiben erhalten. -/
theorem reversible_exchange_has_unique_slot :
    chooseExchange stored newB = some oldB ∧ chooseExchange updated oldB = some newB ∧
      updated.set 3 oldB = stored := by
  decide

theorem ambiguous_exchange_abstains :
    eligible stored (cue {1, 3} 0) = [first, second] ∧
      chooseExchange stored (cue {1, 3} 0) = none := by
  decide

/-- Ein voller Speicher antwortet auf A unverändert. Beim neuen B-Reiz
ruft er zwei Stützen ab und weist die ersetzte Kombination ab. -/
theorem replacement_preserves_other_joint_recall :
    chooseForced (cue {0, 1, 2} 0) stored = [first, second] ∧
    chooseForced (cue {0, 1, 2} 0) updated = [first, second] ∧
    chooseForced (cue {0, 1, 2, 4} 1) updated = [stableB, newB] ∧
    chooseForced (cue {0, 1, 2, 3} 1) updated = [] := by
  decide

end Research.RecruitedSaturatedCover
