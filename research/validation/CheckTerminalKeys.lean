import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-! H105. Input and feedback geometry for 29 motor ports on a million-cell
core. The terminal score concerns the complete delivered key sequence.
Neither the score nor the desired keys are inputs to the controller. -/
namespace Research.TerminalKeys

abbrev Port := Fin 29
abbrev Contact := Fin 256
abbrev Region := Fin 8
abbrev CopySlot := Fin 16

def source (k : Port) (j : Contact) : ℕ :=
  let center := (2*j.val+1) * (1000000 / (2*256))
  center - center % 5 + 1 + k.val + k.val/4

def offset (k : Port) (i : CopySlot) : ℕ :=
  if k.val < 2 then 2*i.val + k.val else 16*k.val + i.val

def receiver (k : Port) (r : Region) (i : CopySlot) := 125000*r.val + offset k i

/-- The extra slot after each four ports skips every inhibitory source. -/
theorem excitatory (k : Port) (j : Contact) :
    source k j % 5 = k.val % 4 + 1 ∧ source k j % 5 ≠ 0 := by
  simp only [source]
  omega

theorem sources_distinct :
    Function.Injective (fun p : Port × Contact => source p.1 p.2) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ (eq : source a i = source b j)
  simp only [source] at eq
  have ij : i = j := by
    apply Fin.ext
    omega
  subst j
  have ab : a = b := by apply Fin.ext; omega
  exact Prod.ext ab rfl

/-- Each consecutive group of 32 contacts lies in exactly its own region.
The true spacing is 3906, since the integer division precedes multiplication. -/
theorem location (k : Port) (j : Contact) :
    source k j < 1000000 ∧ source k j / 125000 = j.val / 32 ∧
    1896 ≤ source k j % 125000 ∧ source k j % 125000 ≤ 123071 := by
  have region : j.val / 32 ≤ 7 := by omega
  have bounds : 125000*(j.val / 32) + 1896 ≤ source k j ∧
      source k j ≤ 125000*(j.val / 32)+123071 := by
    simp only [source]
    omega
  have h : source k j / 125000 = j.val / 32 := by omega
  omega

theorem in_region (k : Port) (j : Contact) (r : Region) :
    source k j / 125000 = r.val ↔ 32*r.val ≤ j.val ∧ j.val < 32*(r.val+1) := by
  rw [(location k j).2.1]
  omega

theorem offset_range (k : Port) (i : CopySlot) : offset k i < 464 := by
  unfold offset
  split <;> omega

theorem receiver_location (k : Port) (r : Region) (i : CopySlot) :
    receiver k r i < 1000000 ∧ receiver k r i / 125000 = r.val ∧
    receiver k r i % 125000 = offset k i := by
  have := offset_range k i
  unfold receiver
  omega

theorem receivers_distinct :
    Function.Injective (fun p : Port × Region × CopySlot => receiver p.1 p.2.1 p.2.2) := by
  rintro ⟨a,r,i⟩ ⟨b,s,j⟩ (eq : receiver a r i = receiver b s j)
  have region : r = s := by
    apply Fin.ext
    rw [← (receiver_location a r i).2.1, ← (receiver_location b s j).2.1, eq]
  subst s
  have slots : offset a i = offset b j := Nat.add_left_cancel eq
  unfold offset at slots
  suffices a.val = b.val ∧ i.val = j.val from
    Prod.ext (Fin.ext this.1) (Prod.ext rfl (Fin.ext this.2))
  split at slots <;> split at slots <;> omega

/-- No contact of either kind coincides with one of the other kind,
even when the two ports are different. This says nothing about paths
through the recurrent core. Feedback receivers can be inhibitory. -/
theorem separate (k b : Port) (j : Contact) (r : Region) (i : CopySlot) :
    source k j ≠ receiver b r i := by
  have := (location k j).2.2.1
  have := (receiver_location b r i).2.2
  have := offset_range b i
  omega

theorem counts :
    (Finset.univ.image fun p : Port × Contact => source p.1 p.2).card = 7424 ∧
    (Finset.univ.image fun p : Port × Region × CopySlot =>
      receiver p.1 p.2.1 p.2.2).card = 3712 := by
  rw [Finset.card_image_of_injective _ sources_distinct,
      Finset.card_image_of_injective _ receivers_distinct]
  simp [Port, Region, CopySlot, Contact, Fintype.card_prod]

theorem per_port (k : Port) :
    (Finset.univ.image (source k)).card = 256 ∧
    (Finset.univ.image fun p : Region × CopySlot => receiver k p.1 p.2).card = 128 := by
  have src : Function.Injective (source k) := by
    intro i j h
    exact congrArg Prod.snd (sources_distinct (a₁ := (k,i)) (a₂ := (k,j)) h)
  have dst : Function.Injective (fun p : Region × CopySlot => receiver k p.1 p.2) := by
    intro i j h
    exact congrArg Prod.snd (receivers_distinct (a₁ := (k,i)) (a₂ := (k,j)) h)
  rw [Finset.card_image_of_injective _ src, Finset.card_image_of_injective _ dst]
  simp [Region, CopySlot, Contact, Fintype.card_prod]

abbrev Trace := {xs : List (Option Port) // xs.length = 8}
def pressed (x : Trace) := x.val.filterMap id
def hit (x : Trace) (target : List Port) := if pressed x = target then 1 else 0

/-- For ls+Enter and pwd+Enter, even identical tap counts already cap
the paired score at one success in two. Pauses can occur anywhere. -/
theorem paired_bound (x y : Trace) (l s p w d enter : Port)
    (same : (pressed x).length = (pressed y).length) :
    hit x [l,s,enter] + hit y [p,w,d,enter] ≤ 1 := by
  unfold hit
  split <;> split <;> try decide
  rename_i hx hy
  simp [hx, hy] at same

theorem sharp (l s p w d enter : Port) :
    ∃ x y : Trace, x ≠ y ∧ pressed x = pressed y ∧
      hit x [l,s,enter] + hit y [p,w,d,enter] = 1 := by
  refine ⟨⟨[some l, some s, some enter, none, none, none, none, none], rfl⟩,
          ⟨[none, some l, some s, some enter, none, none, none, none], rfl⟩, ?_⟩
  simp [hit, pressed]

end Research.TerminalKeys
