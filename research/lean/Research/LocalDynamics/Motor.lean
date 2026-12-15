module

public import Research.Generalization.ActionMemory
public import Research.Perception.SensorimotorPrediction

@[expose] public section

/-! LR-0084. Distinguish the issued signal, the actuator's delivery
and the observation. The existence of a mathematical decoder says
nothing about learning such a decoder or choosing a useful action. -/
namespace Research.LocalDynamics.Motor
open Generalization

variable {A M Y : Type*}

theorem predicts_iff [Nonempty Y] (copy : A → M) (effect : A → Y) :
    (∃ expect : M → Y, ∀ a, expect (copy a) = effect a) ↔
      ∀ a b, copy a = copy b → effect a = effect b :=
  decoder_iff copy effect

theorem faithful_copy [Nonempty Y] (copy : A → M) (effect : A → Y)
    (distinct : Function.Injective effect) :
    (∃ expect : M → Y, ∀ a, expect (copy a) = effect a) ↔ Function.Injective copy := by
  rw [predicts_iff]
  exact ⟨fun h a b eq => distinct (h a b eq),fun h _ _ eq => congrArg effect (h eq)⟩

/-- Two commanded actions can have the same normal consequence.
No outcome-only diagnosis can determine whether a substitution occurred. -/
theorem replacement [DecidableEq A] (effect : A → Y) :
    (∃ correct : A → Y → Bool, ∀ a delivered, correct a (effect delivered) = decide (delivered = a)) ↔
      Function.Injective effect := by
  classical
  constructor
  · rintro ⟨read,exactRead⟩ a b collision
    have same := exactRead a a
    rw [collision,exactRead] at same
    simpa [eq_comm] using same
  · intro inj
    refine ⟨fun a y => decide (y = effect a),?_⟩
    intro a b
    simp [inj.eq_iff]

theorem copy_only (issued : M) (detect : M → Bool) :
    ¬ (detect issued = true ∧ detect issued = false) := by
  simp +contextual

theorem omitted_or_late {deadline delivered : ℕ} (late : deadline < delivered) :
    (∀ t ≤ deadline, decide (t = delivered) = false) ∧ decide (delivered = delivered) = true := by
  simp
  omega

/-- A symmetric mismatch detector with radius ε. The intended and
replacement effects are ordered scalar positions a and b. -/
theorem robust_detection {a b ε : ℝ} (order : a ≤ b) (nonneg : 0 ≤ ε) :
    (∀ y, |y-b| ≤ ε → ε < |y-a|) ↔ 2*ε < b-a := by
  constructor
  · intro all
    by_contra! h
    have common : |(a+b)/2-b| ≤ ε := by rw [abs_le]; constructor <;> linarith
    have also : |(a+b)/2-a| ≤ ε := by rw [abs_le]; constructor <;> linarith
    exact (all _ common).not_ge also
  · intro sep y near
    exact lt_of_lt_of_le (by linarith [(abs_le.mp near).1]) (le_abs_self (y-a))

theorem indistinguishable_origins :
    ∃ (observe : Bool → Bool → Bool),
      (∀ a, observe a false = a) ∧ observe true false = observe false true ∧
      ¬∃ source : Bool → Bool, ∀ issued outside,
          source (observe issued outside) = issued := by
  refine ⟨fun a e => a || e,by simp,rfl,?_⟩
  rintro ⟨read,correct⟩
  have yes : read true = true := correct true false
  have no : read true = false := correct false true
  exact Bool.false_ne_true (no.symm.trans yes)

end Research.LocalDynamics.Motor
