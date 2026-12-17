module

public import Research.Scaling.TemporalCapacity

@[expose] public section

/-! A binary readout emits one observation for each occupied receiver and
arrival slot. A finite set indexes the incoming events, so distinct events
may share a slot. The counting rule is a model premise. -/
namespace Research.Perception.ArrivalBins

open Scaling.TemporalCapacity

variable {Event Slot Receiver : Type*}

/-- For a single receiver, the observed slots are the image of the arrival map.
For several receivers the slot key can be a pair of receiver and time. -/
def occupied [DecidableEq Slot] (events : Finset Event) (arrival : Event → Slot) : Finset Slot :=
  events.image arrival

def spikeCount [DecidableEq Slot] (events : Finset Event) (arrival : Event → Slot) : ℕ :=
  (occupied events arrival).card

/-- Connect occupancy to the existing one-receiver binary raster. -/
def raster {bins : ℕ} (events : Finset Event) (arrival : Event → Fin bins) :
    Raster 1 bins := fun cell => decide (cell.2 ∈ occupied events arrival)

theorem raster_count_occupied {bins : ℕ} (events : Finset Event) (arrival : Event → Fin bins) :
    (Finset.univ.filter fun t => raster events arrival (0, t)).card = spikeCount events arrival := by
  unfold spikeCount
  congr 1
  ext t
  simp [raster]

theorem spikeCount_le [DecidableEq Slot] (events : Finset Event) (arrival : Event → Slot) :
    spikeCount events arrival ≤ events.card :=
  Finset.card_image_le

theorem finite_bins_bound {bins : ℕ} (events : Finset Event) (arrival : Event → Fin bins) :
    spikeCount events arrival ≤ bins := by
  simpa only [spikeCount, Fintype.card_fin] using Finset.card_le_univ (occupied events arrival)

theorem exact_count_iff [DecidableEq Slot] (events : Finset Event) (arrival : Event → Slot) :
    spikeCount events arrival = events.card ↔ Set.InjOn arrival (↑events : Set Event) :=
  Finset.card_image_iff

/-- Independent receivers may share one time bin. Equality of both receiver
and time is the collision that must be excluded for exact counting. -/
theorem local_slots_preserve_count [DecidableEq Receiver] [DecidableEq Slot]
    (events : Finset Event) (receiver : Event → Receiver) (time : Event → Slot)
    (locallyDistinct : ∀ a ∈ events, ∀ b ∈ events,
      receiver a = receiver b → time a = time b → a = b) :
    spikeCount events (fun a => (receiver a, time a)) = events.card := by
  apply (exact_count_iff _ _).mpr
  intro a ha b hb equal
  exact locallyDistinct a ha b hb (congrArg Prod.fst equal) (congrArg Prod.snd equal)

/-- In one slot per occupied receiver, the count only retains the receiver set. -/
theorem simultaneous_receivers [DecidableEq Receiver] [DecidableEq Slot]
    (events : Finset Event) (receiver : Event → Receiver) (time : Slot) :
    spikeCount events (fun a => (receiver a, time)) = spikeCount events receiver := by
  unfold spikeCount occupied
  let key : Receiver → Receiver × Slot := fun r => (r, time)
  change (events.image (key ∘ receiver)).card = (events.image receiver).card
  rw [← Finset.image_image]
  exact Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h

theorem simultaneous_one [DecidableEq Slot] (events : Finset Event) (time : Slot)
    (nonempty : events.Nonempty) : spikeCount events (fun _ => time) = 1 := by
  unfold spikeCount occupied
  rw [Finset.image_const nonempty, Finset.card_singleton]

theorem empty_count [DecidableEq Slot] (arrival : Event → Slot) :
    spikeCount ∅ arrival = 0 := by
  simp [spikeCount, occupied]

/-- Algebraic fast fraction. Order assertions require both totals to be positive.
A readout names a silent case separately with `observedFastShare`. -/
def fastShare (fast slow : ℕ) : ℚ := (fast : ℚ) / ((fast : ℚ) + (slow : ℚ))

def observedFastShare (fast slow : ℕ) : Option ℚ :=
  if fast + slow = 0 then none else some (fastShare fast slow)

theorem order_iff_cross {fast₁ slow₁ fast₂ slow₂ : ℕ}
    (seen₁ : 0 < fast₁ + slow₁) (seen₂ : 0 < fast₂ + slow₂) :
    fastShare fast₁ slow₁ < fastShare fast₂ slow₂ ↔ fast₁ * slow₂ < fast₂ * slow₁ := by
  have pos₁ : 0 < (fast₁ : ℚ) + slow₁ := by exact_mod_cast seen₁
  have pos₂ : 0 < (fast₂ : ℚ) + slow₂ := by exact_mod_cast seen₂
  unfold fastShare
  rw [div_lt_div_iff₀ pos₁ pos₂, mul_add, mul_add, mul_comm (fast₂ : ℚ) fast₁,
    add_lt_add_iff_left]
  exact_mod_cast Iff.rfl

theorem equal_share_of_cross {fast slow receivedFast receivedSlow : ℕ}
    (seen : 0 < fast + slow) (received : 0 < receivedFast + receivedSlow)
    (ratio : fast * receivedSlow = receivedFast * slow) :
    fastShare fast slow = fastShare receivedFast receivedSlow := by
  have pos₁ : 0 < (fast : ℚ) + slow := by exact_mod_cast seen
  have pos₂ : 0 < (receivedFast : ℚ) + receivedSlow := by exact_mod_cast received
  unfold fastShare
  rw [div_eq_div_iff pos₁.ne' pos₂.ne', mul_add, mul_add, mul_comm (receivedFast : ℚ) fast]
  congr 1
  exact_mod_cast ratio

/-- Retaining each fast-to-slow ratio retains the order, even if the two
sites have different positive total counts or one slow count is zero. -/
theorem preserved_share_order {f₁ s₁ f₂ s₂ g₁ r₁ g₂ r₂ : ℕ}
    (input₁ : 0 < f₁ + s₁) (input₂ : 0 < f₂ + s₂)
    (output₁ : 0 < g₁ + r₁) (output₂ : 0 < g₂ + r₂)
    (ratio₁ : f₁ * r₁ = g₁ * s₁) (ratio₂ : f₂ * r₂ = g₂ * s₂) :
    fastShare g₁ r₁ < fastShare g₂ r₂ ↔ fastShare f₁ s₁ < fastShare f₂ s₂ := by
  rw [← equal_share_of_cross input₁ output₁ ratio₁, ← equal_share_of_cross input₂ output₂ ratio₂]

/-- With one receiver for each speed at each of two sites, 3/1 vs 1/3 events
give distinct proportions under separate slots and a tie under coalescence. -/
theorem simultaneous_order_collision :
    let serial := fun n => spikeCount (Finset.range n) id
    let simultaneous := fun n => spikeCount (Finset.range n) (fun _ => (0 : ℕ))
    (fastShare (serial 3) (serial 1), fastShare (serial 1) (serial 3)) = (3 / 4, 1 / 4) ∧
      (fastShare (simultaneous 3) (simultaneous 1), fastShare (simultaneous 1) (simultaneous 3)) =
        (1 / 2, 1 / 2) := by
  have serial (n : ℕ) : spikeCount (Finset.range n) id = n := by
    simp [spikeCount, occupied]
  have coalesced {n : ℕ} (nonempty : 0 < n) :
      spikeCount (Finset.range n) (fun _ => (0 : ℕ)) = 1 :=
    simultaneous_one _ _ ⟨0, Finset.mem_range.mpr nonempty⟩
  dsimp only
  simp only [serial, coalesced (by decide : 0 < 3), coalesced (by decide : 0 < 1)]
  norm_num [fastShare]

end Research.Perception.ArrivalBins
