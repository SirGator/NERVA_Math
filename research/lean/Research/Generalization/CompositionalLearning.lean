module

public import Research.Generalization.PerceptualInvariance

@[expose] public section

namespace Research.Generalization.CompositionalLearning

variable {S A : Type*}

/-- A partial action can be unavailable in the state produced by an
earlier skill. Even individually reliable traces can fail to concatenate. -/
def execute (step : S → A → Option S) : List A → S → Option S
  | [], s => some s
  | a :: rest, s => (step s a).bind (execute step rest)

theorem chain_iff (step : S → A → Option S) (first second : List A) (start goal : S) :
    execute step (first ++ second) start = some goal ↔
    ∃ middle, execute step first start = some middle ∧ execute step second middle = some goal := by
  induction first generalizing start with
  | nil => simp [execute]
  | cons a rest ih =>
    cases h : step start a with
    | none => simp [execute, h]
    | some next => simpa [execute, h] using ih next

def consume (available : Bool) (_ : Unit) : Option Bool :=
  if available then some false else none

theorem individually_available_not_composable :
    execute consume [()] true = some false ∧ execute consume ([()] ++ [()]) true = none :=
  ⟨rfl, rfl⟩

/-- Each observed transition has a source token and a required successor.
Context-free continuation is possible precisely for functional traces. -/
theorem successor_iff {E : Type*} [Nonempty A] (source target : E → A) :
    (∃ fire : A → A, ∀ e, fire (source e) = target e) ↔
    ∀ x y, source x = source y → target x = target y :=
  decoder_iff source target

theorem ambiguous_successor (a b c : A) (diff : b ≠ c) :
    ¬ ∃ fire : A → A, fire a = b ∧ fire a = c := by
  rintro ⟨_, hb, hc⟩
  exact diff (hb.symm.trans hc)

end Research.Generalization.CompositionalLearning
