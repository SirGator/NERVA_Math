module

public import Mathlib

@[expose] public section

/-! A finite bank compares same-channel samples at candidate offsets between
two retinal inputs. A missing sample provides no match. The model describes
visible signals and exact comparison, not acquisition or neural dynamics. -/
namespace Research.Perception.RetinalOffset

abbrev Frame (P Channel Value : Type*) := P → Channel → Option Value

variable {P Channel Value : Type*} [AddCommGroup P] [DecidableEq Value]

def shiftFrame (amount : P) (frame : Frame P Channel Value) : Frame P Channel Value :=
  fun x channel => frame (x - amount) channel

def crop (visible : P → Bool) (frame : Frame P Channel Value) : Frame P Channel Value :=
  fun x channel => if visible x then frame x channel else none

def sample (frame : Frame P Channel Value) (anchor : P) (site : P × Channel) : Option Value :=
  frame (anchor + site.1) site.2

def agree (before after : Option Value) : Bool :=
  before.isSome && decide (before = after)

def matchAt (before after : Frame P Channel Value) (anchor offset : P) (site : P × Channel) : Bool :=
  agree (sample before anchor site) (sample after (anchor + offset) site)

def score (bank : Finset (P × Channel)) (before after : Frame P Channel Value)
    (anchor offset : P) : ℕ :=
  (bank.filter fun site => matchAt before after anchor offset site).card

/-- Report exactly one orientation when the two local pair tests disagree.
The comparison of two present equal samples is symmetric. -/
def direction (before after : Frame P Channel Value) (anchor offset : P) (site : P × Channel) :
    Bool × Bool :=
  let forward := matchAt before after anchor offset site
  let reverse := matchAt after before anchor offset site
  (forward && !reverse, reverse && !forward)

theorem direction_swap (before after : Frame P Channel Value) (anchor offset : P) (site : P × Channel) :
    direction after before anchor offset site = Prod.swap (direction before after anchor offset site) := rfl

theorem stationary_silence (frame : Frame P Channel Value) (anchor offset : P) (site : P × Channel) :
    direction frame frame anchor offset site = (false, false) := by
  simp [direction]

/-- Shifting the two frames separately changes the candidate offset by
the second shift minus the first. The anchor follows the first frame. -/
theorem shifted_score (bank : Finset (P × Channel)) (before after : Frame P Channel Value)
    (anchor offset beforeShift afterShift : P) :
    score bank (shiftFrame beforeShift before) (shiftFrame afterShift after)
      (anchor + beforeShift) (offset + afterShift - beforeShift) = score bank before after anchor offset := by
  unfold score
  congr 1
  apply Finset.filter_congr
  intro site _
  simp only [matchAt, sample, shiftFrame]
  rw [show anchor + beforeShift + site.1 - beforeShift = anchor + site.1 by abel,
    show anchor + beforeShift + (offset + afterShift - beforeShift) + site.1 - afterShift =
      anchor + offset + site.1 by abel]

theorem cropped_match (before after : Frame P Channel Value) (seenBefore seenAfter : P → Bool)
    (anchor offset : P) (site : P × Channel) :
    matchAt (crop seenBefore before) (crop seenAfter after) anchor offset site =
      if seenBefore (anchor + site.1) && seenAfter (anchor + offset + site.1) then
        matchAt before after anchor offset site else false := by
  cases h₁ : seenBefore (anchor + site.1) <;> cases h₂ : seenAfter (anchor + offset + site.1) <;>
    cases h₃ : before (anchor + site.1) site.2 <;> simp [matchAt, sample, crop, agree, h₁, h₂, h₃]

theorem crop_score_le (bank : Finset (P × Channel)) (before after : Frame P Channel Value)
    (seenBefore seenAfter : P → Bool) (anchor offset : P) :
    score bank (crop seenBefore before) (crop seenAfter after) anchor offset ≤ score bank before after anchor offset := by
  apply Finset.card_le_card
  intro site hit
  rw [Finset.mem_filter] at hit ⊢
  refine ⟨hit.1, ?_⟩
  have observed := hit.2
  rw [cropped_match] at observed
  split at observed
  · exact observed
  · simp at observed

theorem visible_score (bank : Finset (P × Channel)) (before after : Frame P Channel Value)
    (seenBefore seenAfter : P → Bool) (anchor offset : P)
    (visible : ∀ site ∈ bank, seenBefore (anchor + site.1) = true ∧
      seenAfter (anchor + offset + site.1) = true) :
    score bank (crop seenBefore before) (crop seenAfter after) anchor offset =
      score bank before after anchor offset := by
  unfold score
  congr 1
  apply Finset.filter_congr
  intro site member
  rw [cropped_match, (visible site member).1, (visible site member).2]
  rfl

/-- A fixed retinal boundary preserves the full bank comparison under a
joint translation when the tested endpoints stay inside at both anchors. -/
theorem joint_visible_score (bank : Finset (P × Channel)) (before after : Frame P Channel Value)
    (seenBefore seenAfter : P → Bool) (anchor offset amount : P)
    (visible : ∀ site ∈ bank, seenBefore (anchor + site.1) = true ∧
      seenAfter (anchor + offset + site.1) = true)
    (visibleShifted : ∀ site ∈ bank, seenBefore (anchor + amount + site.1) = true ∧
      seenAfter (anchor + amount + offset + site.1) = true) :
    score bank (crop seenBefore (shiftFrame amount before)) (crop seenAfter (shiftFrame amount after))
        (anchor + amount) offset = score bank (crop seenBefore before) (crop seenAfter after) anchor offset := by
  rw [visible_score _ _ _ _ _ _ _ visibleShifted, visible_score _ _ _ _ _ _ _ visible]
  simpa only [add_sub_cancel_right] using shifted_score bank before after anchor offset amount amount

theorem full_iff (bank : Finset (P × Channel)) (before after : Frame P Channel Value)
    (anchor offset : P) :
    score bank before after anchor offset = bank.card ↔
      ∀ site ∈ bank, matchAt before after anchor offset site = true := by
  exact Finset.card_filter_eq_iff

/-- A perfect match identifies at most one candidate when the observed
patch across the bank is injective on the candidate set. -/
theorem unique_perfect (bank : Finset (P × Channel)) (before after : Frame P Channel Value)
    (anchor : P) {candidates : Set P} {d₁ d₂ : P}
    (distinct : Set.InjOn (fun d => fun site : bank => sample after (anchor + d) site.val) candidates)
    (first : d₁ ∈ candidates) (second : d₂ ∈ candidates)
    (match₁ : score bank before after anchor d₁ = bank.card)
    (match₂ : score bank before after anchor d₂ = bank.card) :
    d₁ = d₂ := by
  apply distinct first second
  funext site
  have hit₁ := (full_iff bank before after anchor d₁).mp match₁ site.val site.property
  have hit₂ := (full_iff bank before after anchor d₂).mp match₂ site.val site.property
  simp only [matchAt, agree, Bool.and_eq_true, decide_eq_true_eq] at hit₁ hit₂
  exact hit₁.2.symm.trans hit₂.2

theorem periodic_score (bank : Finset (P × Channel)) (before after : Frame P Channel Value)
    (anchor offset period : P) (repeats : ∀ x channel, after (x + period) channel = after x channel) :
    score bank before after anchor (offset + period) = score bank before after anchor offset := by
  unfold score
  congr 1
  apply Finset.filter_congr
  intro site _
  simp only [matchAt, sample]
  rw [show anchor + (offset + period) + site.1 = anchor + offset + site.1 + period by abel, repeats]

/-- Even the whole cyclic retina is ambiguous when the stripe pattern repeats. -/
theorem cyclic_ambiguity :
    let stripe : Frame (ZMod 4) Unit Bool := fun x _ => some (x.val % 2 == 0)
    (0 : ZMod 4) ≠ 2 ∧
      score Finset.univ stripe stripe 0 0 = 4 ∧ score Finset.univ stripe stripe 0 2 = 4 := by
  decide

/-- A contiguous finite window can hide the only feature distinguishing
two translations. Both cropped images still contain visible samples. -/
theorem crop_collision :
    let marker : Frame ℤ Unit Bool := fun x _ => some (decide (x = 1))
    let visible : ℤ → Bool := fun x => decide (0 ≤ x ∧ x ≤ 1)
    shiftFrame 1 marker ≠ shiftFrame 2 marker ∧
      crop visible (shiftFrame 1 marker) = crop visible (shiftFrame 2 marker) := by
  dsimp only
  constructor
  · intro same
    have clash := congrFun (congrFun same 2) ()
    norm_num [shiftFrame] at clash
  · funext x channel
    by_cases inside : 0 ≤ x ∧ x ≤ 1
    · have h₁ : x - 1 ≠ 1 := by omega
      have h₂ : x - 2 ≠ 1 := by omega
      simp [crop, shiftFrame, inside, h₁, h₂]
    · simp [crop, inside]

end Research.Perception.RetinalOffset
