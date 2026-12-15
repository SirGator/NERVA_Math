module

public import Research.Selectivity.LocalCompetition
public import Research.AESM.StructuralPlasticity

@[expose] public section

/-! LR-0078. Isolated exchange at one target, no concurrent weight
update, movement or additional contacts. Only excitatory magnitudes. -/
namespace Research.Selectivity.ContactExchange

open LocalCompetition

noncomputable def attenuation (distance : ℝ) := Real.exp (-distance / 5)
noncomputable def replacement (oldEffective distance : ℝ) :=
  min 0.4 oldEffective * attenuation distance

theorem bounded_decay {d : ℝ} (pos : 0 ≤ d) :
    0 < attenuation d ∧ attenuation d ≤ 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (by linarith)⟩

theorem contact_cap {old d : ℝ} (oldPos : 0 ≤ old) (dist : 0 ≤ d) :
    replacement old d ∈ Set.Icc (0:ℝ) (min 0.4 old) := by
  obtain ⟨p,h⟩ := bounded_decay dist
  have good : 0 ≤ min 0.4 old := le_min (by norm_num) oldPos
  exact ⟨mul_nonneg good p.le,mul_le_of_le_one_right good h⟩

/-- All other contacts keep their nominal delivered amplitudes. -/
theorem incident_bound (rest : Finset ℕ) (score : ℕ → ℝ)
    {oldId freshId : ℕ} (a : oldId ∉ rest) (b : freshId ∉ rest)
    {d : ℝ} (pos : 0 ≤ score oldId) (dist : 0 ≤ d)
    (formula : score freshId = replacement (score oldId) d) :
    (insert freshId rest).card = (insert oldId rest).card ∧
    (∑ e ∈ insert freshId rest, score e) ≤ ∑ e ∈ insert oldId rest, score e ∧
    ∀ e ∈ insert freshId rest, ∃ f ∈ insert oldId rest, score e ≤ score f := by
  have cap := (contact_cap pos dist).2.trans (min_le_right _ _)
  rw [Finset.card_insert_of_notMem b, Finset.card_insert_of_notMem a,
    Finset.sum_insert b, Finset.sum_insert a,formula]
  refine ⟨rfl,add_le_add_left cap _,?_⟩
  intro e he
  rcases Finset.mem_insert.mp he with rfl|live
  · exact ⟨oldId,Finset.mem_insert_self ..,formula.trans_le cap⟩
  · exact ⟨e,Finset.mem_insert_of_mem live,le_rfl⟩

/-- The selected old contact was silent for the response in question.
Only the new contact adds positive drive. -/
theorem idle_safety {own rival θ old d : ℝ} (accepted : θ ≤ own)
    (oldPos : 0 ≤ old) (dist : 0 ≤ d)
    (margin : rival + min 0.4 old < θ) :
    selective own (rival + replacement old d) θ :=
  ⟨accepted, (add_le_add_right (contact_cap oldPos dist).2 _).trans_lt margin⟩

theorem stale_counterexample :
    replacement 0.4 0 ≤ 0.4 ∧ selective 1.1 0.75 1 ∧
      ¬ selective 1.1 (0.75 + replacement 0.4 0) 1 := by
  norm_num [replacement,attenuation,selective]

/-- Joint feasibility for an amplitude shared by two affected sites.
The old cell is below threshold on B. The second cell needs a new B
response. The two A responses are assumed unaffected by this input. -/
theorem recruitment_window {b c α β θ cap : ℝ}
    (first : 0 < α) (second : 0 < β) (silent : c < θ) :
    (∃ w ∈ Set.Icc (0:ℝ) cap, b + α*w < θ ∧ θ ≤ c + β*w) ↔
      (θ-c)/β ≤ cap ∧ (θ-c)/β < (θ-b)/α := by
  have x : ∀ w, b + α*w < θ ↔ w < (θ-b)/α :=
    fun w => by rw [lt_div_iff₀' first]; constructor <;> intro h <;> linarith
  have y : ∀ w, θ ≤ c + β*w ↔ (θ-c)/β ≤ w :=
    fun w => by rw [div_le_iff₀' second]; constructor <;> intro h <;> linarith
  simp only [x,y]
  constructor
  · rintro ⟨w,⟨_,bound⟩,avoid,fire⟩
    exact ⟨fire.trans bound,fire.trans_lt avoid⟩
  · rintro ⟨bound,ok⟩
    exact ⟨_,⟨div_nonneg (sub_nonneg.mpr silent.le) second.le,bound⟩,ok,le_rfl⟩

/-- A comparison of two timing residuals survives perturbations of each
by at most r when the original gap is greater than 2r. -/
theorem timing_margin {x y x' y' r : ℕ} (gap : x + 2*r < y)
    (one : Nat.dist x x' ≤ r) (two : Nat.dist y y' ≤ r) : x' < y' := by
  unfold Nat.dist at *
  omega

theorem ranking_reversal :
    Nat.dist (1000+1500) 2500 < Nat.dist (1200+1500) 2500 ∧
    Nat.dist (1200+1500) 2700 < Nat.dist (1000+1500) 2700 := by decide

/-- Secondary experiment. The count refers to distinct excitatory
incoming contacts in the preceding window, excluding the new contact.
The nominal effective amplitude already includes spatial attenuation. -/
noncomputable def diluted (w : ℝ) (k : ℕ) := w / ((k:ℝ) + 1)

theorem load_antitone {w : ℝ} (pos : 0 ≤ w) :
    Antitone (diluted w) := by
  intro i j h
  exact div_le_div_of_nonneg_left pos (by positivity : 0 < (i:ℝ) + 1)
    (add_le_add_left (Nat.cast_le.mpr h) _)

theorem fixed_four {w : ℝ} (pos : 0 < w) (k : ℕ) :
    diluted w k ≤ w/4 ↔ 3 ≤ k := by
  rw [diluted,div_le_div_iff₀ (by positivity) (by norm_num),mul_le_mul_iff_right₀ pos]
  have : (4:ℝ) ≤ (k:ℝ) + 1 ↔ (3:ℝ) ≤ (k:ℝ) := by constructor <;> intro h <;> linarith
  rw [this]
  exact_mod_cast Iff.rfl

theorem protected_margin (b θ w : ℝ) (k : ℕ) :
    b + diluted w k < θ ↔ w < (θ-b)*((k:ℝ)+1) := by
  rw [diluted, ← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]

/-- A positive contribution can recruit the competing response at
any finite load. The witness is at the threshold after the addition. -/
theorem finite_load_counterexample (k : ℕ) :
    ∃ b : ℝ, 0 ≤ b ∧ selective 1 b 1 ∧ ¬ selective 1 (b + diluted 0.4 k) 1 := by
  have pos : 0 < diluted 0.4 k := by unfold diluted; positivity
  have small := load_antitone (by norm_num : (0:ℝ) ≤ 0.4) (Nat.zero_le k)
  rw [show diluted 0.4 0 = 0.4 by norm_num [diluted]] at small
  refine ⟨1 - diluted 0.4 k, by linarith, ⟨le_rfl,by linarith⟩, ?_⟩
  rintro ⟨_,reject⟩
  linarith

end Research.Selectivity.ContactExchange
