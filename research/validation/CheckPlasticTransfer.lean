import Research.Model.PlasticMemory

/-! Four corners of a single paired-feature test, all nuisance inputs fixed.
The score is the difference of the two motor potentials. A tie is a miss.
The proofs are about possible readouts, independently of their training. -/
namespace Research.PlasticTransfer

def correct (s : Bool → Bool → ℚ) : Prop :=
  s false false < 0 ∧ 0 < s false true ∧ 0 < s true false ∧ s true true < 0

def interaction (s : Bool → Bool → ℚ) : ℚ :=
  s false true + s true false - s false false - s true true

theorem interaction_needed (s : Bool → Bool → ℚ) (ok : correct s) :
    0 < interaction s := by
  obtain ⟨a,b,c,d⟩ := ok
  unfold interaction
  linarith

theorem additive_impossible (a b : Bool → ℚ) (fixed : ℚ) :
    ¬ correct (fun x y => a x + b y + fixed) := by
  intro ok
  have h := interaction_needed _ ok
  unfold interaction at h
  linarith

theorem margin_cost (s : Bool → Bool → ℚ) (m : ℚ)
    (a : s false false ≤ -m) (b : m ≤ s false true)
    (c : m ≤ s true false) (d : s true true ≤ -m) :
    4*m ≤ interaction s := by
  unfold interaction
  linarith

def pairSignal (x y : Bool) : ℚ := if x = y then -1 else 1

theorem pair_suffices : correct pairSignal ∧ interaction pairSignal = 4 := by
  norm_num [correct, interaction, pairSignal]

theorem resists_noise (noise : Bool → Bool → ℚ)
    (small : ∀ x y, -1 < noise x y ∧ noise x y < 1) :
    correct (fun x y => pairSignal x y + noise x y) := by
  have aa := small false false
  have ab := small false true
  have ba := small true false
  have bb := small true true
  norm_num [correct, pairSignal]
  repeat' constructor
  all_goals linarith

#print axioms interaction_needed
#print axioms additive_impossible
#print axioms margin_cost
#print axioms pair_suffices
#print axioms resists_noise

end Research.PlasticTransfer
