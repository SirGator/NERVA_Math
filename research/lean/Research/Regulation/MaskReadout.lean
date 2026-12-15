module

public import Research.Regulation.PatternSeparation

@[expose] public section

/-! LR-0079. The low n bits carry original cell IDs. The replay rejects
any additional bits and checks that none of the input ports is observed. -/
namespace Research.Regulation.MaskReadout

open AESM.GrowthEfficiency PatternSeparation

def decode (n m : ℕ) := (Finset.range n).filter (fun i => m.testBit i)

def pop (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pop m n + (m.testBit n).toNat

theorem bit_count (m n : ℕ) : pop m n = (decode n m).card := by
  induction n with
  | zero => simp [decode,pop]
  | succ n ih =>
    rw [pop,ih]
    unfold decode
    rw [Finset.range_add_one,Finset.filter_insert]
    cases m.testBit n <;> simp

theorem decoded_inter (n a b : ℕ) :
    decode n (a &&& b) = decode n a ∩ decode n b := by
  ext i
  simp [decode,Nat.testBit_and]
  tauto

theorem decoded_union (n a b : ℕ) :
    decode n (a ||| b) = decode n a ∪ decode n b := by
  ext i
  simp [decode,Nat.testBit_or]
  tauto

def probe (n a b : ℕ) : Probe := ⟨decode n a,decode n b⟩

theorem decoded_counts (n a b : ℕ) :
    common (probe n a b) = pop (a &&& b) n ∧
    unionSize (probe n a b) = pop (a ||| b) n ∧
    exclusiveCount (probe n a b) = pop (a ||| b) n - pop (a &&& b) n := by
  have f : common (probe n a b) = pop (a &&& b) n := by
    rw [bit_count,decoded_inter]; rfl
  have g : unionSize (probe n a b) = pop (a ||| b) n := by
    rw [bit_count,decoded_union]; rfl
  exact ⟨f,g,by have := (union_split (probe n a b)).1; omega⟩

def ready (n a b : ℕ) := 0 < pop a n ∧ 0 < pop b n

instance (n a b : ℕ) : Decidable (ready n a b) := by unfold ready; infer_instance

theorem decoded_activity (n a b : ℕ) : ready n a b ↔ bilateral (probe n a b) := by
  simp [ready,bit_count,Finset.card_pos,bilateral,probe]

def score (n a b : ℕ) : ℚ :=
  if ready n a b then ((pop (a ||| b) n - pop (a &&& b) n : ℕ):ℚ) / pop (a ||| b) n else 0

theorem decoded_score (n a b : ℕ) : score n a b = effective (probe n a b) := by
  obtain ⟨_,u,x⟩ := decoded_counts n a b
  by_cases live : ready n a b
  · rw [ratio ((decoded_activity n a b).mp live),u,x]
    simp [score,live]
  · have off := mt (decoded_activity n a b).mpr live
    simp [score,live,effective,off]

theorem excluded_ports {n a b ports : ℕ} (excluded : (a ||| b) &&& ports = 0) :
    unionSize (probe n a b) + pop ports n ≤ n := by
  have d : Disjoint (decode n (a ||| b)) (decode n ports) := by
    rw [Finset.disjoint_iff_inter_eq_empty,← decoded_inter,excluded]
    simp [decode]
  rw [(decoded_counts n a b).2.1, bit_count, bit_count, ← Finset.card_union_of_disjoint d]
  exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _))).trans (Finset.card_range _).le

end Research.Regulation.MaskReadout
