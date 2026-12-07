import Mathlib

/-!
# Broadcast masks, routing and availability versus use

Sources / inspiration: GNWT, RPT, HOT.
Draft v0.2: uncompiled original abstraction; all theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Consciousness.GlobalAccess

def broadcast (signal : X) (mask : I → Bool) : I → Option X := fun i => if mask i then some signal else none
def Receives (x : I → Option X) (i : I) (v : X) : Prop := x i = some v
def UniversalAccess (x : I → Option X) (v : X) : Prop := ∀ i, Receives x i v
def UsesSignal (f : S → Option X → S) (s : S) (v : X) : Prop := f s (some v) ≠ f s none

theorem open_mask_receives (v : X) (m : I → Bool) (i : I) (h : m i = true) : Receives (broadcast v m) i v := by simp [Receives,broadcast,h]
theorem closed_mask_no_receive (v : X) (m : I → Bool) (i : I) (h : m i = false) : ¬ Receives (broadcast v m) i v := by simp [Receives,broadcast,h]
theorem universal_iff_open (v : X) (m : I → Bool) : UniversalAccess (broadcast v m) v ↔ ∀ i, m i = true := by
  constructor
  · intro h i; cases hm : m i with
    | false => exact False.elim (closed_mask_no_receive v m i hm (h i))
    | true => rfl
  · intro h i; exact open_mask_receives v m i (h i)
theorem ignored_signal_not_used (f : S → S) (s : S) (v : X) : ¬ UsesSignal (fun s _ => f s) s v := by simp [UsesSignal]
def RecurrentBroadcastTarget (f : S → S) (read : S → I → Option X) (v : X) (s : S) : Prop := UniversalAccess (read s) v ∧ UniversalAccess (read (f s)) v

end Knowledge.Consciousness.GlobalAccess
