import Research.Model.GuiNavigation
import Research.Model.GuiScaling
import Research.Model.GuiRouting

open Research.GuiScaling

-- 16 × 16 Bildkanäle, 4 Synapsen pro Kanal. Mehrfachkontakte sind möglich.
example {inputs : List Nat} (size : inputs.length = 1000000)
    (budget : inputs.sum = visualContacts (16 * 16)) :
    998976 ≤ inputs.count 0 := by
  have bound := missing_direct_inputs budget
  rw [size] at bound
  exact bound

-- Zwei Motorzellen mit je acht Eingängen aus dem Verarbeitungskern.
example {outputs : List Nat} (size : outputs.length = 1000000)
    (budget : outputs.sum = 2 * 8) :
    999984 ≤ outputs.count 0 := by
  have bound := missing_direct_inputs (sensors := 4) (inputs := outputs) budget
  rw [size] at bound
  exact bound

-- Das Vergrößern des Kerns bei gleicher Sensorzahl verdünnt direkte Kontakte.
example : visualContacts 256 * 256 < visualContacts 256 * 1000000 :=
  visual_contacts_diluted (by decide) (by decide) (by decide)

open Research.GuiRouting

example : budget 256 1000000 = 1000000 := by decide
example : offset 256 1000000 1 = 3907 := by decide
example : offset 256 1000000 256 - offset 256 1000000 255 = 3906 := by decide

-- A shuffled pool of distinct excitatory sources is sliced into equal
-- disjoint blocks. The remainder is not assigned to a privileged channel.
namespace Research.GuiRouting.Readout

def slots (pool ports : Nat) := pool / ports

theorem nonempty {pool ports : Nat} (p : 0 < ports) (enough : ports ≤ pool) :
    0 < slots pool ports := Nat.div_pos enough p

theorem bounded {pool ports i j : Nat} (hi : i < ports) (hj : j < slots pool ports) :
    i * slots pool ports + j < pool := by
  calc
    _ < (i+1) * slots pool ports := by rw [Nat.succ_mul]; omega
    _ ≤ ports * slots pool ports := Nat.mul_le_mul_right _ hi
    _ ≤ pool := Nat.mul_div_le pool ports

theorem disjoint {q i j a b : Nat} (order : i < j) (inside : a < q) :
    i*q + a < j*q + b := by
  have h := Nat.mul_le_mul_right q order
  rw [Nat.succ_mul] at h
  omega

theorem leftover {pool ports : Nat} (p : 0 < ports) :
    pool - ports * slots pool ports < ports := by
  unfold slots
  have := Nat.mod_add_div pool ports
  have := Nat.mod_lt pool p
  omega

example : slots 256 7 = 36 ∧ 256 - 7 * slots 256 7 = 4 := by decide
example : slots 256 2 = 128 := by decide

-- For 16×16 RGB with seven outputs the cap is 256 distinct sources.
-- Only excitatory cells can enter the pool. One in five is inhibitory.
def rgbSources (core : Nat) := slots (min 256 (core - core / 5)) 7

theorem full_pool_iff (core : Nat) :
    rgbSources core = 36 ↔ 314 ≤ core := by
  unfold rgbSources slots
  omega

example : rgbSources 256 = 29 ∧ 7 * rgbSources 256 = 203 := by decide
example : rgbSources 4096 = 36 ∧ rgbSources 1000000 = 36 := by decide

-- Gain 8 / denominator preserves a nominal sum of eight unit inputs
-- exactly when the denominator is the actual number of sources.
-- Cross multiplication says nothing about currents or firing rates.
theorem nominal_sum (core denominator : Nat) :
    rgbSources core * 8 = 8 * denominator ↔ denominator = rgbSources core := by
  omega

example : rgbSources 256 * 8 < 8 * 36 := by decide

end Research.GuiRouting.Readout

namespace Research.GuiNavigation

-- An inclusive 50,000 µs window has a span of 49,999 µs. A fixed
-- conduction delay translates both endpoints without changing the span.
theorem motor_ceiling (n : Nat) (t : Nat → Nat)
    (refractory : ∀ i, i+1 < n → t i + 10000 ≤ t (i+1))
    (span : ∀ i, i < n → t i < t 0 + 50000) : n ≤ 5 := by
  by_contra h
  have := span 5 (by omega)
  have h0 := refractory 0 (by omega)
  have h1 := refractory 1 (by omega)
  have h2 := refractory 2 (by omega)
  have h3 := refractory 3 (by omega)
  have h4 := refractory 4 (by omega)
  norm_num at h0 h1 h2 h3 h4
  omega

theorem two_at_ceiling (s : Action → Nat) (bound : ∀ k, s k ≤ 5)
    (a b : Action) (different : a ≠ b) (ha : s a = 5) (hb : s b = 5) :
    decode s 3 1 = none := by
  cases h : decode s 3 1 with
  | none => rfl
  | some k =>
    have wins := ((desktop_iff s k).mp h).2
    have := bound k
    by_cases same : a = k
    · have h' := wins b (by subst k; exact Ne.symm different)
      omega
    · have h' := wins a same
      omega

-- Symmetric attenuation alone cannot separate perfectly equal counts.
theorem uniform (f : Nat → Nat) (n : Nat) :
    decode (fun _ => f n) 3 1 = none := by
  cases h : decode (fun _ => f n) 3 1 with
  | none => rfl
  | some k =>
    have wins := ((desktop_iff _ _).mp h).2
    by_cases same : k = .left
    · subst k
      exact False.elim (Nat.lt_irrefl _ (wins .right (by decide)))
    · exact False.elim (Nat.lt_irrefl _ (wins .left (Ne.symm same)))

end Research.GuiNavigation

-- A modifier gated on any positive count can prevent every plain key.
-- A stricter external device profile accepts it only on a strict global lead.
-- This guarantees availability conditions, not useful key choices.
namespace Research.GuiRouting.Modifiers

variable {Key : Type} (score : Key → Nat) (modifier : Key → Prop)

def positive (k : Key) := modifier k ∧ 0 < score k
def lead (k : Key) := positive score modifier k ∧
  ∀ j, j ≠ k → score j < score k

theorem at_most_one {a b : Key}
    (ha : lead score modifier a) (hb : lead score modifier b) : a = b := by
  by_contra h
  exact Nat.lt_asymm (ha.2 b (Ne.symm h)) (hb.2 a h)

theorem ordinary_at_maximum {a : Key} (plain : ¬ modifier a)
    (largest : ∀ k, score k ≤ score a) :
    ¬ ∃ k, lead score modifier k := by
  rintro ⟨k, hk⟩
  have ne : a ≠ k := fun e => plain (e.symm ▸ hk.1.1)
  exact Nat.not_lt_of_ge (largest k) (hk.2 a ne)

theorem positive_blocks_plain (m : Key) (hm : modifier m) (fires : 0 < score m) :
    ¬ (∀ k, ¬ positive score modifier k) :=
  fun h => h m ⟨hm, fires⟩

example : lead (fun b : Bool => if b then 5 else 4) (· = true) true := by
  refine ⟨⟨rfl, by decide⟩, ?_⟩
  intro b ne
  cases b <;> simp_all

end Research.GuiRouting.Modifiers
