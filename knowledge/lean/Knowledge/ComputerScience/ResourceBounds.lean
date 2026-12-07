import Mathlib

/-!
# Time, memory and event resource accounting

Sources / inspiration: MATHLIB, NERVA-FRAME.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.ComputerScience.ResourceBounds

structure Cost where
  work : ℕ
  memory : ℕ
  latency : ℕ
def serial (a b : Cost) : Cost := ⟨a.work+b.work,max a.memory b.memory,a.latency+b.latency⟩
def parallel (a b : Cost) : Cost := ⟨a.work+b.work,a.memory+b.memory,max a.latency b.latency⟩
def Within (c budget : Cost) : Prop := c.work ≤ budget.work ∧ c.memory ≤ budget.memory ∧ c.latency ≤ budget.latency
theorem serial_work (a b : Cost) : (serial a b).work = (parallel a b).work := rfl
theorem parallel_memory_ge (a b : Cost) : (serial a b).memory ≤ (parallel a b).memory := by simp [serial,parallel]; omega
theorem parallel_latency_le (a b : Cost) : (parallel a b).latency ≤ (serial a b).latency := by simp [parallel,serial]; omega
theorem within_trans (a b c : Cost) (h : Within a b) (k : Within b c) : Within a c := ⟨le_trans h.1 k.1, le_trans h.2.1 k.2.1,le_trans h.2.2 k.2.2⟩
def SparseEventBudget (events maxDegree work : ℕ) : Prop := work ≤ events*maxDegree
def ResourceMatchedComparisonTarget (a b : Cost) : Prop := a.work=b.work ∧ a.memory=b.memory ∧ a.latency=b.latency

end Knowledge.ComputerScience.ResourceBounds
