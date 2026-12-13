import Research.Model.PathUpdate

/-! The two readers must describe the same partition. The copy result
is a statement about one leaf at a time, independent of recognition. -/
namespace Research.SegmentMemory

structure Span (n : ℕ) where
  lo : ℕ
  hi : ℕ
  proper : lo < hi
  fits : hi ≤ n

variable {n : ℕ}

def mirror (s : Span n) : Span n :=
  ⟨n - s.hi, n - s.lo, by have := s.proper; have := s.fits; omega, by omega⟩

theorem mirror_twice (s : Span n) : mirror (mirror s) = s := by
  cases s
  simp [mirror]
  omega

theorem same_length (s : Span n) : (mirror s).hi - (mirror s).lo = s.hi - s.lo := by
  have := s.proper
  have := s.fits
  simp only [mirror]
  omega

theorem reversed_order (x y : Span n) :
    (mirror y).hi ≤ (mirror x).lo ↔ x.hi ≤ y.lo := by
  have := x.fits
  have := y.fits
  have := y.proper
  simp only [mirror]
  omega

theorem same_containment (x y : Span n) :
    (mirror x).lo ≤ (mirror y).lo ∧ (mirror y).hi ≤ (mirror x).hi ↔
    x.lo ≤ y.lo ∧ y.hi ≤ x.hi := by
  have := x.fits
  have := y.fits
  have := x.proper
  have := y.proper
  simp only [mirror]
  omega

/-- Two flags say that the span touches the preceding or the following
word. Two adjacent singletons of the same role remain distinguishable. -/
inductive Mark
  | outside
  | tagged (role : ℕ) (fromLeft toRight : Bool)
  deriving DecidableEq

open Mark

def left : Mark → Option ℕ
  | tagged r true _ => some r
  | _ => none

def right : Mark → Option ℕ
  | tagged r _ true => some r
  | _ => none

def readStart : Mark → Option (ℕ × Bool)
  | outside => none
  | tagged r b _ => some (r,b)

def turn : Mark → Mark
  | outside => outside
  | tagged r a b => tagged r b a

theorem pair_identifies (a b : Mark)
    (f : readStart a = readStart b) (r : readStart (turn a) = readStart (turn b)) :
    a = b := by
  cases a <;> cases b <;> simp_all [readStart, turn]

theorem single_ambiguous (role : ℕ) :
    ∃ a b, a ≠ b ∧ readStart a = some (role,false) ∧ readStart a = readStart b := by
  exact ⟨tagged role false false,tagged role false true,by simp,rfl,rfl⟩

def fits : Option ℕ → List Mark → Option ℕ → Prop
  | p, [], q => p = q
  | p, m :: tail, q => p = left m ∧ fits (right m) tail q

theorem split (x y : List Mark) (p q : Option ℕ) :
    fits p (x ++ y) q ↔ ∃ z, fits p x z ∧ fits z y q := by
  induction x generalizing p with
  | nil => simp [fits]
  | cons m xs ih =>
    simp only [List.cons_append,fits,ih]
    constructor
    · rintro ⟨u,z,a,b⟩
      exact ⟨z,⟨u,a⟩,b⟩
    · rintro ⟨z,⟨u,a⟩,b⟩
      exact ⟨u,z,a,b⟩

def flipped (x : List Mark) := x.reverse.map turn

theorem reversed_twice (x : List Mark) : flipped (flipped x) = x := by
  have same : turn ∘ turn = id := by
    funext a
    cases a <;> rfl
  simp [flipped,← List.map_reverse,same]

theorem fits_reverse (x : List Mark) (p q : Option ℕ) :
    fits p x q ↔ fits q (flipped x) p := by
  induction x generalizing p q with
  | nil => simp [fits,flipped,eq_comm]
  | cons m xs ih =>
    have u : left (turn m) = right m := by
      cases m with
      | outside => rfl
      | tagged r a b => cases b <;> rfl
    have v : right (turn m) = left m := by
      cases m with
      | outside => rfl
      | tagged r a b => cases a <;> rfl
    have w : flipped (m :: xs) = flipped xs ++ [turn m] := by simp [flipped]
    rw [w, split]
    simp only [fits,u,v]
    constructor
    · rintro ⟨r,h⟩
      exact ⟨right m,(ih _ _).mp h,rfl,r.symm⟩
    · rintro ⟨z,h,r,s⟩
      subst z
      exact ⟨s.symm,(ih _ _).mpr h⟩

section Scores

variable {A : Type}

def mix (u v : A → ℚ) (w : ℚ) (x : A) := (1-w)*u x + w*v x

def Winner (v : A → ℚ) (x : A) := ∀ y, v y ≤ v x

theorem common_winner (u v : A → ℚ) (w : ℚ) (a : 0 ≤ w) (b : w ≤ 1) (x : A)
    (p : Winner u x) (q : Winner v x) : Winner (mix u v w) x := by
  intro y
  exact add_le_add (mul_le_mul_of_nonneg_left (p y) (sub_nonneg.mpr b))
    (mul_le_mul_of_nonneg_left (q y) a)

theorem exchange (u v : A → ℚ) (w : ℚ) (x y : A) :
    mix u v w x < mix u v w y ↔
      (1-w)*(u x-u y) < w*(v y-v x) := by
  unfold mix
  constructor <;> intro h <;> linarith

theorem interior (u v : A → ℚ) (x : A) (a b w : ℚ)
    (lo : a ≤ w) (hi : w ≤ b)
    (p : Winner (mix u v a) x) (q : Winner (mix u v b) x) :
    Winner (mix u v w) x := by
  intro y
  specialize p y
  specialize q y
  unfold mix at *
  rcases le_total (v x-u x) (v y-u y) with l | l
  · nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr l)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr l)]

/-- A joint search can strictly prefer a third answer over both standalone winners. -/
theorem new_solution :
    ∃ (u v : Fin 3 → ℚ),
    (∀ i, i ≠ 0 → u i < u 0) ∧ (∀ i, i ≠ 1 → v i < v 1) ∧
    (∀ i, i ≠ 2 → mix u v (1/2) i < mix u v (1/2) 2) := by
  refine ⟨![4,0,3],![0,4,3],?_⟩
  refine ⟨?_,?_,?_⟩ <;> intro i h <;> fin_cases i <;> norm_num [mix] at *

end Scores

section Dynamic

variable {S : Type}

/-- Every listed transition is allowed and can be completed.
A last layer can restrict its targets to closed states. -/
structure Layer (S : Type) where
  choices : S → Finset S
  enabled : ∀ s, (choices s).Nonempty
  edge : S → S → ℚ

def best (stop : S → ℚ) : List (Layer S) → S → ℚ
  | [], s => stop s
  | l :: ls, s =>
    (l.choices s).sup' (l.enabled s) (fun t => l.edge s t + best stop ls t)

inductive Score (stop : S → ℚ) : List (Layer S) → S → ℚ → Prop
  | nil (s : S) : Score stop [] s (stop s)
  | step {l : Layer S} {ls : List (Layer S)} {s t : S} {v : ℚ}
    (ok : t ∈ l.choices s) (next : Score stop ls t v) :
    Score stop (l :: ls) s (l.edge s t + v)

theorem attainable (stop : S → ℚ) (ls : List (Layer S)) (s : S) :
    Score stop ls s (best stop ls s) := by
  induction ls generalizing s with
  | nil => exact .nil _
  | cons l ls ih =>
    rw [best]
    obtain ⟨t,mem,eq⟩ := Finset.exists_mem_eq_sup' (l.enabled s)
      (fun t => l.edge s t + best stop ls t)
    rw [eq]
    exact .step mem (ih t)

theorem upper (stop : S → ℚ) {ls : List (Layer S)} {s : S} {v : ℚ}
    (run : Score stop ls s v) : v ≤ best stop ls s := by
  induction run with
  | nil => exact le_rfl
  | @step l ls s t v ok _ ih =>
    rw [best]
    exact Finset.le_sup'_of_le _ ok (add_le_add_right ih _)

theorem exact_value (stop : S → ℚ) (ls : List (Layer S)) (s : S) (v : ℚ) :
    v = best stop ls s ↔ Score stop ls s v ∧ ∀ z, Score stop ls s z → z ≤ v := by
  constructor
  · rintro rfl
    exact ⟨attainable stop ls s,fun _ h => upper stop h⟩
  · rintro ⟨h,k⟩
    exact le_antisymm (upper stop h) (k _ (attainable stop ls s))

end Dynamic

section Copy

variable {α : Type}

/-- Exactly k nonempty disjoint, ordered text fragments. Gaps and
unused leading or trailing tokens are arbitrary, including empty. -/
inductive Pieces : ℕ → List α → List α → Prop
  | empty (source : List α) : Pieces 0 [] source
  | take {k : ℕ} {value rest piece : List α} (gap : List α)
      (positive : piece ≠ []) (tail : Pieces k value rest) :
      Pieces (k+1) (piece ++ value) (gap ++ piece ++ rest)

variable {value source : List α} {k : ℕ}

theorem extend (h : Pieces k value source) (xs : List α) :
    Pieces k value (xs ++ source) := by
  cases h with
  | empty => exact .empty _
  | take gap pos tail =>
    simpa [List.append_assoc] using Pieces.take (xs ++ gap) pos tail

theorem ordered (h : Pieces k value source) : value.Sublist source := by
  induction h with
  | empty => exact List.nil_sublist _
  | @take k value rest piece gap _ _ ih =>
    rw [List.append_assoc]
    exact (ih.append_left piece).trans (List.sublist_append_right gap _)

theorem construct (h : value.Sublist source) :
    Pieces value.length value source := by
  induction h with
  | slnil => exact .empty _
  | cons a _ ih => exact extend ih [a]
  | cons_cons a _ ih => exact Pieces.take [] (piece:=[a]) (by simp) ih

theorem fragments_iff :
    (∃ i, Pieces i value source) ↔ value.Sublist source := by
  exact ⟨fun ⟨_,h⟩ => ordered h,fun h => ⟨_,construct h⟩⟩

theorem bounded (h : Pieces k value source) :
    k ≤ value.length ∧ value.length ≤ source.length := by
  refine ⟨?_,(ordered h).length_le⟩
  induction h with
  | empty => exact le_rfl
  | take _ pos _ ih =>
    rw [List.length_append]
    have := List.length_pos_iff.mpr pos
    omega

theorem one_iff (ne : value ≠ []) :
    Pieces 1 value source ↔ value <:+: source := by
  constructor
  · intro h
    cases h with
    | @take _ _ rest _ gap _ tail =>
      cases tail with
      | empty => exact ⟨gap,rest,by simp⟩
  · rintro ⟨gap,rest,rfl⟩
    simpa using Pieces.take gap ne (Pieces.empty rest)

theorem gap_witness :
    Pieces 2 [1,3] [1,2,3] ∧ ¬ Pieces 1 [1,3] [1,2,3] := by
  constructor
  · exact Pieces.take [] (piece:=[1]) (by simp)
      (Pieces.take [2] (piece:=[3]) (by simp) (Pieces.empty []))
  · rw [one_iff (by decide)]
    decide

theorem nested_copy {parent : List α} {j : ℕ}
    (h : Pieces k value parent) (ha : Pieces j parent source) :
    ∃ i, Pieces i value source := by
  exact fragments_iff.mpr ((ordered h).trans (ordered ha))

/-- The runnable checker uses integer word identities. The bound is
per leaf. It allows sharing and does not enforce a tree grammar. -/
def accepts (xs : List ℕ) (goals : List (List ℕ)) :=
  goals.all fun ys => ys.isSublist xs

theorem accepts_iff (xs : List ℕ) (goals : List (List ℕ)) :
    accepts xs goals = true ↔ ∀ ys ∈ goals, ∃ i, Pieces i ys xs := by
  simp only [accepts,List.all_eq_true,List.isSublist_iff_sublist,fragments_iff]

end Copy
end Research.SegmentMemory
