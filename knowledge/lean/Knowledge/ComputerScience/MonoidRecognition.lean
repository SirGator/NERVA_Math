import Mathlib

/-!
# Finite word processing and residual languages

Sources / inspiration: MATHLIB, ANGLUIN.
Draft v0.10: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted; scientific transfer requires validation.
-/

namespace Knowledge.ComputerScience.MonoidRecognition

noncomputable section

def scan (step : S → A → S) (s : S) (w : List A) : S := w.foldl step s
def Accepts (step : S → A → S) (good : S → Prop) (s : S) (w : List A) : Prop := good (scan step s w)
theorem scan_append (step : S → A → S) (s : S) (u v : List A) : scan step s (u++v)=scan step (scan step s u) v := by simp [scan,List.foldl_append]
theorem same_state_same_suffix (step : S → A → S) (good : S → Prop) (s : S) (u v : List A) (h : scan step s u=scan step s v) (w : List A) : Accepts step good s (u++w) ↔ Accepts step good s (v++w) := by unfold Accepts; rw [scan_append,scan_append,h]
theorem distinguishing_suffix_separates (step : S → A → S) (good : S → Prop) (s : S) (u v w : List A) (h : Accepts step good s (u++w)) (hn : ¬Accepts step good s (v++w)) : scan step s u ≠ scan step s v := by intro he; exact hn ((same_state_same_suffix step good s u v he w).mp h)

end

end Knowledge.ComputerScience.MonoidRecognition
