import Research.Cognitive.Metaplasticity
import Research.Integration.JointReachability

namespace Research

variable {Obs : Type} {s : System Obs} {old fresh : Channel}
  {write : Bool → Obs} {hold : Obs} {n : ℕ} {gap : ℝ}

/-- G9 erzwingt auf einem erreichbaren Pfad eine echte Absenkung.
Vollständiges Einfrieren und rein verstärkende Regeln scheitern beide. -/
theorem G9.requires_decrease (h : G9 s old fresh write hold n gap) :
    ∃ st, s.Reachable st ∧ ∃ o, s.memory (s.advance st o) fresh < s.memory st fresh := by
  by_contra! mono
  obtain ⟨hg, _, _, first, _, works⟩ := h
  let ys := List.replicate n (write true)
  have allowed : ∀ o ∈ ys, Evidence write hold o := by
    intro o ho
    exact Or.inr ⟨true, (List.mem_replicate.mp ho).2⟩
  have up : s.memory s.initial fresh + gap ≤ s.memory (s.run (first ++ ys)) fresh := by
    simpa [ys] using (works [] (by simp)).2 true 0
  have down : s.memory (s.run (first ++ ys ++ List.replicate n (write false))) fresh ≤
      s.memory s.initial fresh := by
    simpa using (works ys allowed).2 false 0
  rw [System.run_append] at down
  have bound := holds_after_tail s (fun st => s.memory s.initial fresh + gap ≤ s.memory st fresh)
    (fun st hr hx o => hx.trans (mono st hr o)) (s.reachable_run _) up
    (List.replicate n (write false))
  exact (not_le_of_gt (lt_add_of_pos_right _ hg)) (bound.trans down)

/-- Die zwei Evidenzfolgen müssen sogar bei identischem Startzustand
verschiedene Nachfolger erzeugen. Das gilt bei beliebiger Netzgröße. -/
theorem G9.distinct_evidence (h : G9 s old fresh write hold n gap) :
    write true ≠ write false := by
  obtain ⟨hg, _, _, first, _, works⟩ := h
  have both := (works [] (by simp)).2
  intro same
  have hi := both true 0
  have lo := both false 0
  simp only [same, ↓reduceIte, Bool.false_eq_true] at hi lo
  exact (not_le_of_gt (lt_add_of_pos_right _ hg)) (hi.trans lo)

end Research
