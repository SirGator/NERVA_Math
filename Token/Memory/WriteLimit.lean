import Token.Memory.LocalWrite
import NERVA.Dynamics.WriteLimit

/-!
# Relating the local release budget to the dialogue graph

Each element of the list is the signed pre/post product of one actual
release. No assumption is made about the order, task or graph trajectory.
The result concerns exact arithmetic, not rounding, recall or learning.
-/

namespace NERVA.Token.WriteLimit
open NERVA.Dynamics.WriteLimit
noncomputable section

def written (s e : ℝ) : ℝ :=
  synapticTraceWrite 1 s (13 / 20 * synapticWriteGate (-1/2) 12 (-6) (-12) e s * (9/40 * e))

theorem realized (s p pre post : ℝ) :
    synapticTraceStep 1 s (13 / 20 *
      synapticWriteGate (-1/2) 12 (-6) (-12) (p * pre * post) s) pre post p =
      written s (p * pre * post) := by
  unfold synapticTraceStep written
  congr 1
  ring

theorem clip_form (s e : ℝ) :
    written s e = max (-(9 / 10)) (min (9 / 10) (candidate s e)) := by
  have h : synapticWriteGate (-1/2) 12 (-6) (-12) e s = gain e s := by
    simp only [synapticWriteGate, gain, Dynamics.TraceStability.z]
    congr 1
    ring
  unfold written synapticTraceWrite candidate
  rw [h, one_mul]
  congr 2
  ring

theorem below_limit {k : ℕ} (size : k ≤ 1536) : budget k ≤ 3089 / 4000 := by
  have h : (k : ℝ) ≤ 1536 := by exact_mod_cast size
  unfold budget
  linarith

theorem release_safe {s e : ℝ} {k : ℕ} (initial : |s| ≤ budget k)
    (size : k + 1 ≤ 1536) (bounded : |e| ≤ 1) :
    written s e = candidate s e ∧ |written s e| ≤ budget (k+1) := by
  have bound := advance initial bounded
  have h := abs_le.mp (bound.trans (below_limit size))
  have same : written s e = candidate s e := by
    rw [clip_form, min_eq_right (by linarith), max_eq_right (by linarith)]
  exact ⟨same, same.symm ▸ bound⟩

theorem run {s : ℝ} {k : ℕ} (es : List ℝ) (initial : |s| ≤ budget k)
    (size : k + es.length ≤ 1536) (bounded : ∀ e ∈ es, |e| ≤ 1) :
    es.foldl written s = es.foldl candidate s ∧
    |es.foldl written s| ≤ budget (k + es.length) := by
  induction es generalizing s k with
  | nil => exact ⟨rfl, initial⟩
  | cons e es ih =>
    simp only [List.length_cons] at size
    obtain ⟨eq,h⟩ := release_safe initial (by omega) (bounded e (by simp))
    have step := ih h (by omega) (fun u hu => bounded u (by simp [hu]))
    simp only [List.length_cons, List.foldl_cons]
    rw [show k + (es.length + 1) = k + 1 + es.length by omega, ← eq]
    exact step

/-- Apply this to any prefix up to 1024 tokens at three ticks per
token, counting all events, including any delimiters and output. -/
theorem from_rest (c : LocalWrite.Config) (h : ℝ) (xs es : List ℝ)
    (ticks : xs.length ≤ 3072) (events : es.length ≤ LocalWrite.count c (LocalWrite.start h) xs)
    (bounded : ∀ e ∈ es, |e| ≤ 1) :
    es.foldl written 0 = es.foldl candidate 0 ∧ |es.foldl written 0| ≤ 3089 / 4000 := by
  have hc := LocalWrite.initial_bound c h xs
  have n : 0 + es.length ≤ 1536 := by omega
  have valid := run es (by norm_num [budget] : |(0 : ℝ)| ≤ budget 0) n bounded
  exact ⟨valid.1,valid.2.trans (below_limit n)⟩

end
end NERVA.Token.WriteLimit
