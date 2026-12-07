import Mathlib
import Knowledge.Neurobiology.FeedforwardInhibitoryWindow
import Knowledge.Foundations.Locality

/-!
# Same excitation can produce different detection depending on inhibition timing

Sources / inspiration: MATHLIB, INHIBITION, NERVA-FRAME.
Draft v0.8: original abstraction; not compiled. Proof bodies are unverified.
Open propositions do not assert empirical or philosophical truth.
-/

namespace Knowledge.CrossDomain.TemporalInhibitoryBridge

noncomputable section

open Knowledge.Neurobiology.FeedforwardInhibitoryWindow
open Knowledge.Foundations.Locality
theorem excitation_only_insufficient (e i θ : ℝ) (d t s : ℕ) (ht : t<d) (hs : d≤s) (he : θ≤e) (hi : e-i<θ) : ¬ FactorsThrough (fun _ : ℕ => e) (fun k => θ≤net e i d k) := by
  obtain ⟨hp,hn⟩ := transient_detection e i θ d t s ht hs he hi
  apply impossible_local_target _ _ t s rfl
  intro h; rw [h] at hp; exact (not_le.mpr hn) hp

end

end Knowledge.CrossDomain.TemporalInhibitoryBridge
