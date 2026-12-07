import Mathlib

/-!
# Readout interference, overlap and protection margins

Sources / inspiration: MATHLIB, BENNA, NERVA-COUPLING.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.ArtificialIntelligence.MemoryInterference

open Finset
def read [Fintype I] (w x : I → ℝ) : ℝ := ∑ i, w i*x i
def update [Fintype I] (w v : I → ℝ) : I → ℝ := fun i => w i+v i
def Orthogonal [Fintype I] (a b : I → ℝ) : Prop := read a b=0
def Interference [Fintype I] (w v x : I → ℝ) : ℝ := read (update w v) x-read w x
theorem read_add [Fintype I] (w v x : I → ℝ) : read (update w v) x=read w x+read v x := by unfold read update; simp only [add_mul,Finset.sum_add_distrib]
theorem interference_update [Fintype I] (w v x : I → ℝ) : Interference w v x=read v x := by unfold Interference; rw [read_add]; ring
theorem orthogonal_protects [Fintype I] (w v x : I → ℝ) (h : Orthogonal v x) : read (update w v) x=read w x := by rw [read_add,h,add_zero]
theorem simultaneous_preservation [Fintype I] (w v : I → ℝ) (patterns : Set (I → ℝ)) (h : ∀ x ∈ patterns, Orthogonal v x) : ∀ x ∈ patterns, read (update w v) x=read w x := by intro x hx; exact orthogonal_protects w v x (h x hx)
def AutonomousOrthogonalUpdateTarget [Fintype I] (local : I → ℝ → ℝ) (w : I → ℝ) (old : Set (I → ℝ)) (newCue : I → ℝ) : Prop := (∀ x ∈ old, Orthogonal (fun i => local i (w i)) x) ∧ 0 < read (fun i => local i (w i)) newCue

end Knowledge.ArtificialIntelligence.MemoryInterference
