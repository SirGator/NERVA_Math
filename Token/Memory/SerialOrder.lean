import Token.Memory.ContextualGeneration

/-!
Each training triple comes in all six orders. A probe fixes two positions
and varies the third, always within the same split. A deterministic
continuation cannot spell both answers after a state collision.
-/

namespace NERVA.Token.SerialOrder

abbrev Pair := Fin 6 × Fin 6

/-- Two sets for each residue modulo five, with the sixth letter special. -/
def blocks : List (List ℕ) :=
  (List.range 5).flatMap fun i =>
    [[i, (i+1)%5, 5], [i, (i+1)%5, (i+3)%5]]

/-- Order is immaterial for inclusion in the training split. -/
def completions (train : Bool) (p : Pair) : List ℕ :=
  (List.range 6).filter fun c =>
    p.1.val != c && p.2.val != c &&
    (blocks.any fun row =>
      row.contains p.1.val && row.contains p.2.val && row.contains c) == train

def pairs : List Pair :=
  (List.finRange 6).flatMap fun i =>
    ((List.finRange 6).filter fun j => i != j).map fun j => (i,j)

theorem pairs_size : pairs.length = 30 := by decide

theorem distinct : pairs.Nodup := by decide

set_option maxHeartbeats 1500000 in
theorem balanced : ∀ t : Bool, ∀ p ∈ pairs,
    (completions t p).length = 2 ∧ (completions t p).Nodup := by
  decide +kernel

/-- A success can mean exact spelling with a stop. Its only necessary
property here is that it fixes the symbol in the varied position. -/
def hits (t : Bool) (win : Pair → ℕ → Bool) : ℕ :=
  (pairs.map fun p => (completions t p).countP (win p)).sum

variable {S : Type} [DecidableEq S]

def separates (state : ℕ → S) : List ℕ → Bool
  | [c,d] => decide (state c ≠ state d)
  | _ => false

def differences (t : Bool) (state : Pair → ℕ → S) : ℕ :=
  pairs.countP fun p => separates (state p) (completions t p)

theorem one_pair (cs : List ℕ) (len : cs.length = 2) (nd : cs.Nodup)
    (win : ℕ → Bool) (state : ℕ → S) (decode : S → ℕ)
    (correct : ∀ c, win c → decode (state c) = c) :
    cs.countP win ≤ 1 + (separates state cs).toNat := by
  match cs with
  | [] | [_] | _ :: _ :: _ :: _ => simp at len
  | [c,d] =>
    by_cases h : state c = state d
    · have ne : c ≠ d := by simpa using nd
      have notBoth : ¬(win c = true ∧ win d = true) := by
        rintro ⟨hc, hd⟩
        exact ne ((correct c hc).symm.trans ((congrArg decode h).trans (correct d hd)))
      cases hc : win c <;> cases hd : win d <;>
        simp_all [separates]
    · cases hc : win c <;> cases hd : win d <;>
        simp [separates, h, hc, hd]

theorem state_bound (t : Bool) (win : Pair → ℕ → Bool)
    (state : Pair → ℕ → S) (decode : S → ℕ)
    (correct : ∀ p c, win p c → decode (state p c) = c) :
    hits t win ≤ 30 + differences t state := by
  unfold hits differences
  rw [← pairs_size]
  have bal := balanced t
  generalize pairs = xs at bal ⊢
  induction xs with
  | nil => simp
  | cons p ps ih =>
    have hp := bal p (by simp)
    have h := one_pair _ hp.1 hp.2 (win p) (state p) decode (correct p)
    have ht := ih (fun q hq => bal q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons]
    split <;> rename_i eq <;> simp [eq] at h <;> omega

theorem missing_position (t : Bool) (win : Pair → ℕ → Bool)
    (state : Pair → S) (decode : S → ℕ)
    (correct : ∀ p c, win p c → decode (state p) = c) : hits t win ≤ 30 := by
  have bound := state_bound t win (fun p _ => state p) decode correct
  have independent (p : Pair) (cs : List ℕ) :
      separates (fun _ => state p) cs = false := by
    match cs with
    | [] | [_] | [_,_] | _ :: _ :: _ :: _ => simp [separates]
  simpa [differences, independent] using bound

/-- The state after reading the prompt must still distinguish the paired
inputs even when one or two tokens of feedback precede the varied output.
Relabeling the port IDs is allowed via the fixed function `letter`. -/
theorem generation {X Y : Type}
    (net : ContinuousDynamics.System S X Y) (feedback : Y → List X)
    (letter : Y → ℕ) (index : ℕ) (t : Bool)
    (win : Pair → ℕ → Bool) (state : Pair → ℕ → S)
    (correct : ∀ p c, win p c →
      letter (net.continuation feedback (state p c) [] index) = c) :
    hits t win ≤ 30 + differences t state :=
  state_bound t win state
    (fun s => letter (net.continuation feedback s [] index)) correct

end NERVA.Token.SerialOrder
