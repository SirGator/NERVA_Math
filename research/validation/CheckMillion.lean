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
