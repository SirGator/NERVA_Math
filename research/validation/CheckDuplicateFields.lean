import Mathlib

/-!
H245. Die Listen enthalten Codes sichtbarer 8 × 8 Felder. A steht
für die wiederholte Umgebung, C für den Ersatz und B für den Rest.
Die Zerlegung setzt voraus, dass auch Randfelder und Verschiebungen
berücksichtigt wurden. Ob sie auf eine Aufnahme zutrifft, muss am
Bild geprüft werden. V ist in beiden Auswertungen dieselbe Menge
vertrauter Codes.
-/
namespace Research.DuplicateFields

variable {I : Type} [DecidableEq I] (V : Finset I) (A B C : List I)

def menge (s : List I) := s.toFinset ∩ V
def anzahl (s : List I) (x : I) := if x ∈ V then s.count x else 0

/-- Die zweite Kopie von A bewahrt alle alten Muster. Nur vertraute
Zugänge außerhalb von A und B können die Menge verändern. -/
theorem gleiche_menge :
    menge V (A ++ A ++ B) = menge V (C ++ A ++ B) ↔
      ∀ x ∈ C, x ∈ V → x ∈ A ∨ x ∈ B := by
  constructor
  · intro h x hc hv
    have hx : x ∈ menge V (C ++ A ++ B) := by simp [menge,hc,hv]
    rw [← h] at hx
    simpa [menge,hv] using hx
  · intro h
    ext x
    simp only [menge,Finset.mem_inter,List.mem_toFinset,List.mem_append,or_self]
    exact ⟨fun ⟨ha,hv⟩ => ⟨ha.imp_left Or.inr,hv⟩,
      fun ⟨ha,hv⟩ => ⟨ha.elim (fun hc => hc.elim (fun c => h x c hv) Or.inl) Or.inr,hv⟩⟩

/-- Die gemeinsamen Vorkommen kürzen sich bei exakten Zählern. -/
theorem verschiedene_anzahl :
    anzahl V (A ++ A ++ B) ≠ anzahl V (C ++ A ++ B) ↔
      ∃ x ∈ V, A.count x ≠ C.count x := by
  rw [Ne,funext_iff]
  push Not
  apply exists_congr
  intro x
  by_cases hv : x ∈ V <;> simp [anzahl,hv,List.count_append]

theorem verdeckt (h : ∀ x ∈ C, x ∈ V → x ∈ A ∨ x ∈ B)
    (x : I) (hv : x ∈ V) (ha : x ∈ A) (hc : x ∉ C) :
    menge V (A ++ A ++ B) = menge V (C ++ A ++ B) ∧
    anzahl V (A ++ A ++ B) ≠ anzahl V (C ++ A ++ B) := by
  refine ⟨(gleiche_menge V A B C).mpr h,(verschiedene_anzahl V A B C).mpr ⟨x,hv,?_⟩⟩
  exact ne_of_gt (by simpa [List.count_eq_zero_of_not_mem hc] using List.count_pos_iff.mpr ha)

/-- Auch exakte Häufigkeiten verlieren die Reihenfolge. Die beiden
Umgebungen können sich auf verschiedene Teile der Frage beziehen. -/
theorem tausch :
    anzahl V (A ++ C ++ B) = anzahl V (C ++ A ++ B) := by
  funext x
  simp only [anzahl,List.count_append,add_comm (A.count x) (C.count x)]

/-- Wenn die vertauschten Aufträge unterschiedliche Antworten verlangen,
kann keine feste Auslese allein aus diesen Häufigkeiten beide liefern. -/
theorem nicht_unterscheidbar {Y : Type} (a b : Y) (h : a ≠ b) :
    ¬ ∃ f : (I → ℕ) → Y, f (anzahl V (A ++ C ++ B)) = a ∧
      f (anzahl V (C ++ A ++ B)) = b := by
  rintro ⟨f,ha,hb⟩
  rw [tausch V A B C] at ha
  exact h (ha.symm.trans hb)

end Research.DuplicateFields
