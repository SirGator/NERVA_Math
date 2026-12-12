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

end Research.GuiRouting.Readout
