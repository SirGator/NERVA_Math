import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! E9a. All cues, scores and orderings belong to the external evaluator.
A fixed response is tested at one checkpoint. A history-dependent predictor
need not be a function of the two characters or their equality. -/
namespace Research.EchoMixed

inductive Reply | a | d | silent deriving DecidableEq
abbrev Cue := List Char
abbrev Trial := Cue × Reply
abbrev Rule := Cue → Reply

def novel := "bekw".toList
def bare (gs : List Char) : List Trial := gs.map fun g => ([g], .a)
def pads (gs : List Char) : List Trial :=
  gs.flatMap fun g => [([g,' '], .a), ([' ',g], .a)]
def doubles (gs : List Char) : List Trial := gs.map fun g => ([g,g], .d)
def mixed : List Trial := novel.flatMap fun g =>
  (novel.filter (· != g)).map fun h => ([g,h], .d)
def standard := bare novel ++ doubles novel
def fixed := pads novel ++ doubles novel
def distinctTrials := bare novel ++ fixed ++ mixed
def earlier := "xoimvu".toList
def effects : List Trial := [(['a'], .a), (['d'], .d)]
def scored := bare earlier ++ pads earlier ++ doubles earlier ++ distinctTrials ++ effects
def displays := scored.map Prod.fst ++ [[' '], [' ',' ']]

/-- The two control images have no target. Both orders of each unequal
pair are included. No model response is counted twice in the 54 trials. -/
theorem design :
    standard.length = 8 ∧ fixed.length = 12 ∧ mixed.length = 12 ∧
    distinctTrials.length = 28 ∧ scored.length = 54 ∧ displays.length = 56 ∧
    displays.Nodup := by
  decide

theorem both_orders (g h : Char) (hg : g ∈ novel) (hh : h ∈ novel) :
    ([g,h], Reply.d) ∈ mixed ↔ g ≠ h := by
  simp [mixed, hg, hh, ne_comm]

def hits (r : Rule) (ts : List Trial) := ts.countP fun t => r t.1 == t.2

theorem shuffle (r : Rule) {s t : List Trial} (h : s.Perm t) : hits r s = hits r t :=
  h.countP_eq _

/-- Adding the three reported scores counts each same-letter double twice. -/
theorem overlap (r : Rule) :
    hits r standard + hits r fixed + hits r mixed =
      hits r distinctTrials + hits r (doubles novel) := by
  simp only [hits, standard, fixed, distinctTrials, List.countP_append]
  omega

/-- Even granting an independent response to each bare letter, an equality
test sees the same bit on a letter plus space as on two different letters. -/
def equalityRule (same different : Reply) (other : Rule) : Rule
  | [g,h] => if g = h then same else different
  | t => other t

theorem conflict (same different : Reply) (other : Rule) :
    let r := equalityRule same different other
    hits r fixed + hits r mixed ≤ 16 ∧
    (hits r fixed = 12 → hits r mixed = 0) ∧
    (0 < hits r mixed → hits r (pads novel) = 0 ∧ hits r fixed ≤ 4) := by
  let opt := equalityRule same different (fun _ => .a)
  intro r
  have hf : hits r fixed = hits opt fixed := rfl
  have hm : hits r mixed = hits opt mixed := rfl
  have hp : hits r (pads novel) = hits opt (pads novel) := rfl
  rw [hf, hm, hp]
  unfold opt
  cases same <;> cases different <;> decide

/-- Giving all four bare letters full credit still leaves at least
eight misses on the 28 novel displays. -/
theorem novel_bound (same different : Reply) (other : Rule) :
    hits (equalityRule same different other) distinctTrials ≤ 20 := by
  let r := equalityRule same different other
  have h : hits r fixed + hits r mixed ≤ 16 := (conflict same different other).1
  have b : hits r (bare novel) ≤ (bare novel).length := List.countP_le_length
  have n : (bare novel).length = 4 := by decide
  change hits r distinctTrials ≤ 20
  simp only [hits, distinctTrials, List.countP_append] at h b ⊢
  omega

theorem sharp :
    let dup := equalityRule .d .a (fun _ => .a)
    let width := equalityRule .d .d (fun _ => .a)
    hits dup standard = 8 ∧ hits dup fixed = 12 ∧ hits dup mixed = 0 ∧
    hits width fixed + hits width mixed = 16 ∧ hits width distinctTrials = 20 := by
  decide

/-- The 5th padded single falls at position 9 with a single first,
at position 10 with a double first. Resuming the same sequence after
the probe retains the alternation of left and right placements. -/
def training (doubleFirst : Bool) : List Cue :=
  let left := ['x',' ']
  let right := [' ','x']
  let both := ['x','x']
  (List.replicate 6 (if doubleFirst then [both,left,both,right] else [left,both,right,both])).flatten

def padded (cs : List Cue) := cs.countP fun c => c.contains ' '

theorem split_probe (doubleFirst : Bool) :
    let t := training doubleFirst
    let k := if doubleFirst then 10 else 9
    let first := t.take k
    let rest := t.drop k
    first ++ rest = t ∧ first.length = k ∧ rest.length = 24 - k ∧
    padded (first.dropLast) = 4 ∧ padded first = 5 ∧ padded rest = 7 ∧
    padded t = 12 ∧ t.count ['x','x'] = 12 := by
  cases doubleFirst <;> decide

end Research.EchoMixed
