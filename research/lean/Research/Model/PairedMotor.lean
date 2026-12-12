module
import all Research.Model.Grounding
public import Research.Model.Grounding
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fintype.Card
public section

/-! # LR-0060. What information must reach an adaptive controller?

A world is a response to a history of *individual* physical actions. World
parameters, sensor noise and timing must be fixed within each arm. View is
the effective sensory input, not a task label. Key may include idle.
The seed, plasticity and any motor echo belong to S. No judge enters a step.
-/
namespace Research.PairedMotor

variable {S View Key Trial : Type}

abbrev World (View Key : Type) := List Key → View

variable (c : S → View → S × Key) (w v : World View Key) (s : S)

abbrev run := Grounding.dialogue c s w

def seen (n : Nat) := w (run c w s n).2

def emitted (n : Nat) := (c (run c w s n).1 (seen c w s n)).2

/-- An observation difference at the *same* state and physical history,
strictly before the end of the observation window. -/
def Witness (n : Nat) : Prop :=
  ∃ i < n, (∀ j < i, seen c w s j = seen c v s j) ∧
    run c w s i = run c v s i ∧ seen c w s i ≠ seen c v s i

theorem coupling (n : Nat) :
    ((∀ i < n, seen c w s i = seen c v s i) ∧ run c w s n = run c v s n) ∨
    Witness c w v s n := by
  induction n with
  | zero => exact Or.inl ⟨by simp, rfl⟩
  | succ n ih =>
    rcases ih with ⟨same, eq⟩ | ⟨i, hi, h⟩
    · by_cases obs : seen c w s n = seen c v s n
      · left
        constructor
        · intro i hi
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
          · exact obs
          · exact same i lt
        · unfold seen at obs
          rw [eq] at obs
          unfold run at *
          simp only [Grounding.dialogue, eq, obs]
      · exact Or.inr ⟨n, Nat.lt_succ_self _, same, eq, obs⟩
    · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, h⟩

/-- Equality only needs to hold along the observed paths. The two worlds
may have different responses to untried keys. -/
theorem indistinguishable (n : Nat) (same : ∀ i < n, seen c w s i = seen c v s i) :
    run c w s n = run c v s n := by
  rcases coupling c w v s n with h | ⟨i, hi, _, _, diff⟩
  · exact h.2
  · exact False.elim (diff (same i hi))

/-- The sensor erases the differences along one arm. The worlds may
still differ arbitrarily for other actions. The state may also continue
to change within each arm. -/
theorem repetition {Raw : Type} (sensor : Raw → View) (a b : World Raw Key)
    (rounds duration : Nat)
    (collision : ∀ i < rounds * duration,
      let p := (run c (sensor ∘ a) s i).2
      sensor (a p) = sensor (b p)) :
    run c (sensor ∘ a) s (rounds * duration) =
    run c (sensor ∘ b) s (rounds * duration) := by
  by_contra diff
  obtain ⟨i, hi, _, ne⟩ := Grounding.prefix_witness _ _ _ _ _ diff
  exact ne (collision i hi)

theorem trace_length (n : Nat) : (run c w s n).2.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => unfold run at *; simp [Grounding.dialogue, ih]

theorem trace_take {n i : Nat} (hi : i ≤ n) :
    (run c w s n).2.take i = (run c w s i).2 := by
  induction n with
  | zero => simp [run, Grounding.dialogue, show i = 0 by omega]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact List.take_of_length_le (trace_length c w s _).le
    · have h : i ≤ n := Nat.le_of_lt_succ lt
      have enough : i ≤ (run c w s n).2.length := by rw [trace_length]; exact h
      unfold run
      rw [Grounding.dialogue, List.take_append_of_le_length enough]
      exact ih h

/-- Audit a command without supplying a prefix to the controller. Every
position must be reached by its own preceding decisions. -/
theorem sequence_iff (xs : List Key) :
    (run c w s xs.length).2 = xs ↔
    ∀ p k rest, xs = p ++ k :: rest → emitted c w s p.length = k := by
  constructor
  · rintro success p k rest rfl
    have eq := trace_take c w s
      (show p.length + 1 ≤ (p ++ k :: rest).length by simp)
    rw [success, List.take_length_add_append] at eq
    change p ++ [k] = (run c w s p.length).2 ++ [emitted c w s p.length] at eq
    exact (List.singleton_inj.mp (List.append_inj_right eq (trace_length c w s _).symm)).symm
  · induction xs using List.reverseRecOn with
    | nil => exact fun _ => rfl
    | append_singleton xs k ih =>
      intro every
      have prior : (run c w s xs.length).2 = xs := by
        apply ih
        rintro p a rest rfl
        exact every p a (rest ++ [k]) (by simp)
      rw [List.length_append, List.length_singleton]
      change (run c w s xs.length).2 ++ [emitted c w s xs.length] = _
      rw [prior, every xs k [] rfl]

/-- At the first required branch, later feedback (including the result
of running a command) cannot account for the choice. If the current views
agree, a past distinction must still be carried by state. -/
theorem branch_requires_context (p : List Key) {a b : Key} (ha : List Key) (hb : List Key)
    (different : a ≠ b)
    (left : (run c w s (p ++ a :: ha).length).2 = p ++ a :: ha)
    (right : (run c v s (p ++ b :: hb).length).2 = p ++ b :: hb) :
    Witness c w v s (p.length + 1) ∧
    (seen c w s p.length = seen c v s p.length →
      (run c w s p.length).1 ≠ (run c v s p.length).1 ∧ Witness c w v s p.length) := by
  have neq : emitted c w s p.length ≠ emitted c v s p.length := by
    rw [(sequence_iff c w s _).mp left p a ha rfl, (sequence_iff c v s _).mp right p b hb rfl]
    exact different
  have retain (obs : seen c w s p.length = seen c v s p.length) :
      (run c w s p.length).1 ≠ (run c v s p.length).1 := by
    intro eq
    exact neq (by unfold emitted; rw [obs, eq])
  constructor
  · rcases coupling c w v s (p.length + 1) with ⟨same, _⟩ | h
    · have eq := indistinguishable c w v s p.length (fun i hi => same i (by omega))
      exact False.elim (retain (same _ (Nat.lt_succ_self _)) (congrArg Prod.fst eq))
    · exact h
  · intro obs
    refine ⟨retain obs, ?_⟩
    rcases coupling c w v s p.length with ⟨_, eq⟩ | h
    · exact False.elim (retain obs (congrArg Prod.fst eq))
    · exact h

/-- Computed from two actual recordings. A difference after the last
decision is deliberately excluded. -/
def contrast [DecidableEq View] (n : Nat) : Bool :=
  (List.range n).any fun i => decide (seen c w s i ≠ seen c v s i)

theorem contrast_iff [DecidableEq View] (n : Nat) :
    contrast c w v s n = true ↔ Witness c w v s n := by
  simp only [contrast, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, diff⟩
    rcases coupling c w v s n with ⟨same, _⟩ | h
    · exact False.elim (diff (same i hi))
    · exact h
  · rintro ⟨i, hi, _, _, diff⟩
    exact ⟨i, hi, diff⟩

/-- Matched trials, allowing different seeds across pairs. The two judges
have incompatible acceptance sets on the same response, e.g. reversed
bindings of two keys or different predicted effects of the same key.
Only trials with sensor contrast can contribute two hits. -/
theorem paired_budget [DecidableEq View] (trials : List Trial)
    (init : Trial → S) (a b : Trial → World View Key) (n : Trial → Nat)
    (passA passB : Trial → S × List Key → Bool)
    (exclusive : ∀ t x, passA t x = true → passB t x = false) :
    trials.countP (fun t => passA t (run c (a t) (init t) (n t))) +
    trials.countP (fun t => passB t (run c (b t) (init t) (n t))) ≤
    trials.length + trials.countP (fun t => contrast c (a t) (b t) (init t) (n t)) := by
  induction trials with
  | nil => simp
  | cons t ts ih =>
    simp only [List.countP_cons, List.length_cons]
    by_cases h : contrast c (a t) (b t) (init t) (n t) = true
    · rw [ite_eq_left h]
      split <;> split <;> omega
    · have eq : run c (a t) (init t) (n t) = run c (b t) (init t) (n t) := by
        rcases coupling c (a t) (b t) (init t) (n t) with pair | witness
        · exact pair.2
        · exact False.elim (h ((contrast_iff _ _ _ _ _).mpr witness))
      rw [ite_eq_right h, eq]
      split
      · rename_i hit
        rw [exclusive t _ hit]
        simp only [Bool.false_eq_true, ite_false]
        omega
      · split <;> omega

/-- A remapping changes the effects of individual ports before the display
is formed. The display is free to depend on the complete effect history. -/
def layout (screen : World View Key) (m : Equiv.Perm Key) : World View Key :=
  fun keys => screen (keys.map m)

variable [DecidableEq Key] (screen : World View Key) (m : Equiv.Perm Key)

/-- Only the first n physical events can be observed through the screen
by the end of window n+1. If neither swapped port occurred, even the
last key and the full adaptive state agree. -/
theorem hidden_swap (x y : Key) (n : Nat)
    (hx : x ∉ (run c (layout screen m) s n).2)
    (hy : y ∉ (run c (layout screen m) s n).2) :
    run c (layout screen m) s (n + 1) =
    run c (layout screen ((Equiv.swap x y).trans m)) s (n + 1) := by
  by_contra diff
  obtain ⟨i, hi, _, ne⟩ := Grounding.prefix_witness _ _ _ _ _ diff
  apply ne
  apply congrArg screen
  apply List.map_congr_left
  intro k hk
  have reached : k ∈ (run c (layout screen m) s n).2 := by
    apply List.mem_of_mem_take (i := i)
    rw [trace_take c _ s (Nat.le_of_lt_succ hi)]
    exact hk
  have left : k ≠ x := fun h => hx (h ▸ reached)
  have right : k ≠ y := fun h => hy (h ▸ reached)
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne left right]

/-- Full identification of *every* permutation needs feedback from all
but at most one port. This does not assume the screen is injective, and
does not say that a single instructed action needs the entire layout. -/
theorem coverage [Fintype Key] (n : Nat) (read : S × List Key → Equiv.Perm Key)
    (accurate : ∀ p, read (run c (layout screen p) s (n + 1)) = p) :
    Fintype.card Key ≤ (run c (layout screen m) s n).2.toFinset.card + 1 ∧
    Fintype.card Key ≤ n + 1 := by
  let tried := (run c (layout screen m) s n).2.toFinset
  have one : (Finset.univ \ tried).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have eq := hidden_swap c s screen m x y n
      (fun h => (Finset.mem_sdiff.mp hx).2 (List.mem_toFinset.mpr h))
      (fun h => (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr h))
    have same := congrArg read eq
    rw [accurate, accurate] at same
    have atX := congrArg (fun p : Equiv.Perm Key => p x) same
    change m x = m (Equiv.swap x y x) at atX
    rw [Equiv.swap_apply_left] at atX
    exact m.injective atX
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ tried), Finset.card_univ] at one
  have size := (run c (layout screen m) s n).2.toFinset_card_le
  rw [trace_length] at size
  unfold tried at one
  omega

/-- For a fixed schedule of individual probes with an injective observed
effect per key the coverage threshold is also sufficient. This states
existence of an external decoder, with no training guarantee. -/
theorem ideal_layout_iff (probe : List Key) (effect : Key → View)
    (visible : Function.Injective effect) :
    (∃ read : List View → Equiv.Perm Key, ∀ p : Equiv.Perm Key,
      read (probe.map (effect ∘ p)) = p) ↔
    ∀ x y, x ∉ probe → y ∉ probe → x = y := by
  rw [Grounding.identifiable_iff (fun p : Equiv.Perm Key => probe.map (effect ∘ p)) (fun p => p)]
  constructor
  · intro separated x y hx hy
    have eq : Equiv.swap x y = Equiv.refl Key := by
      apply separated
      apply List.map_congr_left
      intro k hk
      have left : k ≠ x := fun h => hx (h ▸ hk)
      have right : k ≠ y := fun h => hy (h ▸ hk)
      simp [Equiv.swap_apply_of_ne_of_ne left right]
    have atX := congrArg (fun p : Equiv.Perm Key => p x) eq
    simpa using atX.symm
  · intro one p q obs
    have agree (x : Key) (mem : x ∈ probe) : p x = q x :=
      visible (List.map_inj_left.mp obs x mem)
    apply Equiv.ext
    intro x
    by_cases mem : x ∈ probe
    · exact agree x mem
    · let y := q.symm (p x)
      have link : q y = p x := q.apply_symm_apply _
      have eq : x = y := by
        by_cases hit : y ∈ probe
        · exact p.injective ((agree y hit).trans link).symm
        · exact one x y mem hit
      exact link.symm.trans (congrArg q eq.symm)

end Research.PairedMotor
