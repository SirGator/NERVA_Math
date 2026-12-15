module

public import Research.Ladder.Retention
public import Research.Regulation.MaskReadout

@[expose] public section

/-! LR-0080. The width is an explicit parameter. An independent check
rejects set bits above the recorded width before running the comparisons. -/
namespace Research.Ladder.Masks

open Regulation.MaskReadout Exclusivity

abbrev Raw := ℕ → ℕ

def clear (used denied : ℕ) := used ^^^ (used &&& denied)

def merge (r : Raw) (ids : List ℕ) :=
  ids.foldr (fun i acc => r i ||| acc) 0

def onlyMask (pool : List ℕ) (r : Raw) (i : ℕ) :=
  clear (r i) (merge r (pool.filter (· != i)))

def stableMask (pool : List ℕ) (a b : Raw) (i : ℕ) :=
  onlyMask pool a i &&& onlyMask pool b i

def trial (n : ℕ) (a b : Raw) : Trial := ⟨decode n ∘ a, decode n ∘ b⟩

theorem clear_eq (n x y : ℕ) :
    decode n (clear x y) = decode n x \ decode n y := by
  ext i
  simp only [decode,clear,Finset.mem_filter,Finset.mem_sdiff,Nat.testBit_xor,Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> simp

theorem merge_eq (n : ℕ) (r : Raw) (ids : List ℕ) :
    decode n (merge r ids) = ids.toFinset.biUnion (decode n ∘ r) := by
  induction ids with
  | nil => simp [merge,decode]
  | cons i tail ih =>
    change decode n (r i ||| merge r tail) = _
    rw [decoded_union,ih,List.toFinset_cons]
    ext x
    simp

theorem only_eq (n : ℕ) (p : List ℕ) (r : Raw) (i : ℕ) :
    decode n (onlyMask p r i) = exclusive p.toFinset (decode n ∘ r) i := by
  have filter : (p.filter (· != i)).toFinset = p.toFinset.erase i := by
    ext x; simp [and_comm]
  rw [onlyMask,clear_eq,merge_eq,filter]
  rfl

theorem stable_eq (n : ℕ) (p : List ℕ) (a b : Raw) (i : ℕ) :
    decode n (stableMask p a b i) = robust p.toFinset (trial n a b) i := by
  rw [stableMask,decoded_inter,only_eq,only_eq]
  rfl

theorem gain_eq (n : ℕ) (p : List ℕ) (a b x y : Raw) (i : ℕ) :
    decode n (clear (stableMask p a b i) (x i ||| y i)) =
      gain p.toFinset (trial n x y) (trial n a b) i := by
  rw [clear_eq,decoded_union,stable_eq]
  rfl

theorem retain_eq (n : ℕ) (p : List ℕ) (a b : Raw) (i prev : ℕ) :
    decode n (prev &&& stableMask p a b i) = decode n prev ∩ robust p.toFinset (trial n a b) i := by
  rw [decoded_inter,stable_eq]

end Research.Ladder.Masks
