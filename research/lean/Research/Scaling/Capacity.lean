import Research.Cognitive.WorkingMemory

namespace Research.Scaling

variable {Obs : Type} {s : System Obs} {k : ℕ} {a : Access Obs k}

/-- Man zählt nur unterscheidbare Codes, die der Abruf tatsächlich sieht.
Neben den zwei Werten pro Platz ist auch die leere Position abfragbar. -/
theorem capacity_G8 (h : G8 s a) {Code : Type} [Fintype Code]
    (encode : s.State → Code) (read : Code → Fin k → ℝ)
    (visible : ∀ st, s.Reachable st → ∀ i,
      read (encode st) i = s.readout (s.advance st (a.cue i))) :
    3 ^ k ≤ Fintype.card Code := by
  choose train load using h.load []
  let code := fun v => encode (s.run ([] ++ train v))
  have decode (v : Fin k → Option Bool) (i : Fin k) : read (code v) i = signal (v i) := by
    unfold code
    rw [visible _ (s.reachable_run _), (h.readCue _ (s.reachable_run _) i).1, load]
  have inj : Function.Injective code := by
    intro x y he
    funext i
    have eq : signal (x i) = signal (y i) := by rw [← decode, ← decode, he]
    generalize x i = u, y i = v at *
    rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;> norm_num [signal] at *
  simpa [Fintype.card_fun, Fintype.card_option] using Fintype.card_le_of_injective code inj

theorem finite_cells (h : G8 s a) {n q : ℕ}
    (encode : s.State → Fin n → Fin q) (read : (Fin n → Fin q) → Fin k → ℝ)
    (visible : ∀ st, s.Reachable st → ∀ i,
      read (encode st) i = s.readout (s.advance st (a.cue i))) :
    3 ^ k ≤ q ^ n := by
  simpa [Fintype.card_fun] using capacity_G8 h encode read visible

end Research.Scaling
