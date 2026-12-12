import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! E8f. Symbolic displays for the passive tests in
NERVA_Modell/research/echo/E8f.md. Each occupied cell and each space
advances the cursor by one column. The cursor-only hypothesis is one
deterministic function of that final column for the entire test at one
guest and checkpoint. A history-dependent response is a different hypothesis.
All symbols, answers and labels here belong to the evaluator.
-/
namespace Research.EchoCursor

inductive Glyph | x | o | i | m | v | u deriving DecidableEq
inductive Reply | a | d | silent deriving DecidableEq

abbrev Display := List (Option Glyph)
abbrev Trial := Display × Reply
abbrev Rule := Display → Reply

def novel : List Glyph := [.i, .m, .v, .u]
def forms : List Glyph := [.x, .o] ++ novel
def controls : List Display := [[none], [none, none]]

def single (g : Glyph) : Trial := ([some g], .a)
def double (g : Glyph) : Trial := ([some g, some g], .d)
def padded (g : Glyph) : List Trial :=
  [([some g, none], .a), ([none, some g], .a)]

def standard (g : Glyph) := [single g, double g]
def fixed (g : Glyph) := padded g ++ [double g]
def unique (g : Glyph) := [single g] ++ fixed g
def displays := (forms.flatMap unique).map Prod.fst ++ controls

/-- Only the 24 labelled displays are scored. The two space-only
controls remain unlabelled, even when the network is silent. -/
theorem design :
    (forms.flatMap unique).length = 24 ∧ displays.length = 26 ∧ displays.Nodup ∧
    (novel.flatMap standard).length = 8 ∧ (novel.flatMap fixed).length = 12 ∧
    (novel.flatMap unique).length = 16 := by decide

def point (reply target : Reply) := if reply = target then 1 else 0
def score (rule : Rule) (tests : List Trial) :=
  (tests.map fun t => point (rule t.1) t.2).sum

theorem silence : point .silent .a = 0 ∧ point .silent .d = 0 := by decide

/-- A reordering preserves each score under a fixed rule. -/
theorem shuffle (rule : Rule) {a b : List Trial} (h : a.Perm b) :
    score rule a = score rule b :=
  (h.map _).sum_eq

/-- Summing the two separate scores counts each double twice. -/
theorem overlap (rule : Rule) (gs : List Glyph) :
    score rule (gs.flatMap standard) + score rule (gs.flatMap fixed) =
      score rule (gs.flatMap unique) + score rule (gs.map double) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp [score, standard, fixed, unique, padded] at ih ⊢
    omega

def cursor (p : Nat → Reply) : Rule := fun display => p display.length

/-- A fixed cursor rule can reproduce this response table exactly iff
every reply agrees with the blank control at that column. This includes
silence and tests consistency on these displays only. -/
theorem controls_iff (rule : Rule) :
    (∃ p, ∀ d ∈ displays, rule d = cursor p d) ↔
    ∀ d ∈ displays, rule d = rule (List.replicate d.length none) := by
  constructor
  · rintro ⟨p, hp⟩ d hd
    have present : ∀ t ∈ displays, List.replicate t.length none ∈ displays := by decide
    rw [hp d hd, hp _ (present d hd)]
    simp [cursor]
  · exact fun h => ⟨fun n => rule (List.replicate n none), h⟩

/-- Exact tallies for an arbitrary set of shapes. Column two can have
one of three responses. It is shared by the double and both padded singles. -/
theorem cursor_scores (p : Nat → Reply) (gs : List Glyph) :
    let a := point (p 1) .a
    let b := point (p 2) .a
    let d := point (p 2) .d
    score (cursor p) (gs.flatMap standard) = gs.length * (a + d) ∧
    score (cursor p) (gs.flatMap fixed) = gs.length * (b + b + d) ∧
    score (cursor p) (gs.flatMap unique) = gs.length * (a + b + b + d) := by
  intro a b d
  induction gs with
  | nil => simp [score]
  | cons g gs ih =>
    simp [score, cursor, standard, fixed, unique, single, double, padded, Nat.add_mul,
      a, b, d] at ih ⊢
    omega

/-- For four new forms the bounds are 8/8, 8/12 and 12/16 respectively.
For all six forms they are 12/12, 12/18 and 18/24. Perfect standard
performance forces exactly one hit per fixed triple. -/
theorem bounds (p : Nat → Reply) (gs : List Glyph) :
    let s := score (cursor p) (gs.flatMap standard)
    let f := score (cursor p) (gs.flatMap fixed)
    let u := score (cursor p) (gs.flatMap unique)
    s ≤ 2 * gs.length ∧ f ≤ 2 * gs.length ∧ u ≤ 3 * gs.length ∧
      s + f ≤ 3 * gs.length ∧
      (s = 2 * gs.length → f = gs.length ∧ u = 2 * gs.length) := by
  intro s f u
  obtain ⟨hs, hf, hu⟩ := cursor_scores p gs
  unfold s f u
  rw [hs, hf, hu]
  cases h₁ : p 1 <;> cases h₂ : p 2 <;> simp [point] <;> omega

/-- Two cursor rules witness all three separate maxima. -/
theorem sharp (gs : List Glyph) :
    let natural := cursor fun n => if n = 1 then .a else .d
    let constant := cursor fun _ => .a
    score natural (gs.flatMap standard) = 2 * gs.length ∧
    score constant (gs.flatMap fixed) = 2 * gs.length ∧
    score constant (gs.flatMap unique) = 3 * gs.length := by
  intro natural constant
  have hn := cursor_scores (fun n => if n = 1 then .a else .d) gs
  have hc := cursor_scores (fun _ => .a) gs
  unfold natural constant
  simp [point] at hn hc
  omega

/-- Detect two identical occupied cells. The rule has no counting operation
and does not consult the labels. Whether a network uses it is untested. -/
def duplicates : Rule
  | some g :: some h :: _ => if g = h then .d else .a
  | _ => .a

/-- Every tested double repeats one shape. Replacing just one shape
by a different one defeats the rule at the very same cursor position. -/
theorem perfect_without_counting :
    score duplicates (forms.flatMap standard) = 12 ∧
    score duplicates (forms.flatMap fixed) = 18 ∧
    score duplicates (forms.flatMap unique) = 24 ∧
    score duplicates (novel.flatMap standard) = 8 ∧
    score duplicates (novel.flatMap fixed) = 12 ∧
    duplicates [some .x, some .o] = .a ∧
    duplicates [some .x, some .x] = .d := by decide

theorem not_a_count_rule :
    ¬ ∃ p : Nat → Reply, ∀ d : Display, duplicates d = p (d.countP Option.isSome) := by
  rintro ⟨p, h⟩
  have a : Reply.a = p 2 := h [some .x, some .o]
  have b : Reply.d = p 2 := h [some .x, some .x]
  exact (by decide : Reply.a ≠ Reply.d) (a.trans b.symm)

end Research.EchoCursor
