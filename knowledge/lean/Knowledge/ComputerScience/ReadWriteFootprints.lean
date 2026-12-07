import Mathlib

/-!
# Functional state updates with disjoint write regions

Sources / inspiration: MATHLIB.
Draft v0.9: original abstraction; not compiled. Proof bodies are unverified.
Open propositions are not asserted as true; empirical transfer requires validation.
-/

namespace Knowledge.ComputerScience.ReadWriteFootprints

noncomputable section

def writeAt [DecidableEq I] (s : I → V) (i : I) (v : V) : I → V := fun j => if j=i then v else s j
theorem read_written [DecidableEq I] (s : I → V) (i : I) (v : V) : writeAt s i v i = v := by simp [writeAt]
theorem read_other [DecidableEq I] (s : I → V) (i j : I) (v : V) (h : j ≠ i) : writeAt s i v j = s j := by simp [writeAt,h]
theorem disjoint_writes_commute [DecidableEq I] (s : I → V) (i j : I) (u v : V) (h : i ≠ j) : writeAt (writeAt s i u) j v = writeAt (writeAt s j v) i u := by
  funext k; by_cases hi : k=i <;> by_cases hj : k=j <;> simp_all [writeAt]
theorem last_write_wins [DecidableEq I] (s : I → V) (i : I) (u v : V) : writeAt (writeAt s i u) i v = writeAt s i v := by
  funext k; by_cases h : k=i <;> simp [writeAt,h]

end

end Knowledge.ComputerScience.ReadWriteFootprints
