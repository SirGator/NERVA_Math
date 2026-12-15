module

public import Research.AESM.GrowthEfficiency

@[expose] public section

/-! LR-0079. Exact rational arithmetic on pairs of response sets.
A missing denominator and a failed two-sided activity gate are distinct. -/
namespace Research.Regulation.PatternSeparation

open AESM.GrowthEfficiency

def unionSize (p : Probe) := (active p).card
def common (p : Probe) := (p.a ∩ p.b).card
def exclusiveCount (p : Probe) := (selectA p).card + (selectB p).card
def mass (p : Probe) := p.a.card + p.b.card
def bilateral (p : Probe) : Prop := p.a.Nonempty ∧ p.b.Nonempty

instance (p : Probe) : Decidable (bilateral p) := by unfold bilateral; infer_instance

def overlap (p : Probe) : Option ℚ :=
  if unionSize p = 0 then none else some ((common p : ℚ) / unionSize p)

def separation (p : Probe) := (overlap p).map (fun q => 1-q)

def effective (p : Probe) : ℚ :=
  if bilateral p then (separation p).getD 0 else 0

theorem absent (p : Probe) : overlap p = none ↔ p.a = ∅ ∧ p.b = ∅ := by
  simp [overlap,unionSize,active]

theorem active_union {p : Probe} (both : bilateral p) : 0 < unionSize p :=
  Finset.card_pos.mpr (both.1.mono Finset.subset_union_left)

theorem union_split (p : Probe) : exclusiveCount p + common p = unionSize p ∧
    unionSize p + common p = mass p := by
  have u := Finset.card_union_add_card_inter p.a p.b
  have a := Finset.card_sdiff_add_card p.a p.b
  have b := Finset.card_sdiff_add_card p.b p.a
  rw [Finset.union_comm] at b
  unfold exclusiveCount common unionSize active selectA selectB mass
  omega

theorem ratio {p : Probe} (both : bilateral p) :
    effective p = (exclusiveCount p : ℚ) / unionSize p := by
  have h := active_union both
  have hr : 0 < (unionSize p:ℚ) := by exact_mod_cast h
  have split : (exclusiveCount p:ℚ) + common p = unionSize p := by
    exact_mod_cast (union_split p).1
  simp [effective,both,separation,overlap,h.ne']
  field_simp
  linarith

theorem unit_interval (p : Probe) : effective p ∈ Set.Icc (0:ℚ) 1 := by
  by_cases both : bilateral p
  · have h : 0 < (unionSize p:ℚ) := by exact_mod_cast active_union both
    rw [ratio both]
    refine ⟨by positivity, (div_le_iff₀ h).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast (show exclusiveCount p ≤ unionSize p by have := (union_split p).1; omega)
  · simp [effective,both]

theorem perfect (p : Probe) : effective p = 1 ↔ bilateral p ∧ Disjoint p.a p.b := by
  by_cases b : bilateral p
  · have h : 0 < (unionSize p:ℚ) := by exact_mod_cast active_union b
    have split := (union_split p).1
    rw [ratio b,div_eq_iff h.ne',one_mul, Nat.cast_inj, and_iff_right b,
      Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    change exclusiveCount p = unionSize p ↔ common p = 0
    omega
  · simp [effective,b]

theorem one_sided : ∃ p : Probe, separation p = some 1 ∧ effective p = 0 :=
  ⟨⟨{1},∅⟩,by simp [separation,overlap,effective,common,bilateral,unionSize,active]⟩

theorem threshold_test {p : Probe} (both : bilateral p) {num den : ℕ} (d : 0 < den) :
    (num:ℚ)/den ≤ effective p ↔ num * unionSize p ≤ exclusiveCount p * den := by
  have h : 0 < (unionSize p:ℚ) := by exact_mod_cast active_union both
  rw [ratio both,div_le_div_iff₀ (by positivity) h]
  exact_mod_cast Iff.rfl

theorem gain_iff {p q : Probe} (bp : bilateral p) (bq : bilateral q) :
    effective p < effective q ↔ common q * unionSize p < common p * unionSize q := by
  have a := active_union bp
  have b := active_union bq
  have x : 0 < (unionSize p:ℚ) := by exact_mod_cast a
  have y : 0 < (unionSize q:ℚ) := by exact_mod_cast b
  simp [effective,bp,bq,separation,overlap,a.ne',b.ne']
  rw [div_lt_div_iff₀ y x]
  exact_mod_cast Iff.rfl

theorem fixed_mass {p q : Probe} (bp : bilateral p) (bq : bilateral q)
    (same : mass p = mass q) :
    effective p < effective q ↔ common q < common p := by
  rw [gain_iff bp bq]
  have h : 0 < mass p := by have := active_union bp; have := (union_split p).2; omega
  conv => rhs; rw [← Nat.mul_lt_mul_right h]
  have eq : common q * mass p + common p * unionSize q =
      common p * mass p + common q * unionSize p := by
    conv => lhs; lhs; rhs; rw [← (union_split p).2]
    conv => rhs; lhs; rhs; rw [same,← (union_split q).2]
    ring
  omega

/-- If both probes heavily recruit a finite pool, overlap is unavoidable. -/
theorem density_ceiling {p : Probe} (b : bilateral p) {n : ℕ} (fits : unionSize p ≤ n) :
    effective p ≤ 2 - (mass p:ℚ) / n := by
  have hu : 0 < (unionSize p:ℚ) := by exact_mod_cast active_union b
  have hn : (unionSize p:ℚ) ≤ n := by exact_mod_cast fits
  have rel : (exclusiveCount p:ℚ) + mass p = 2 * unionSize p := by
    exact_mod_cast (show exclusiveCount p + mass p = 2 * unionSize p by
      obtain ⟨_,_⟩ := union_split p; omega)
  rw [ratio b]
  have bound := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℚ) (mass p)) hu hn
  apply le_trans _ (sub_le_sub_left bound 2)
  rw [le_sub_iff_add_le, ← add_div,div_le_iff₀ hu]
  exact rel.le

theorem asymmetric_performance :
    ∃ p : Probe, bilateral p ∧ effective p = 9/10 ∧ selectB p = ∅ := by
  refine ⟨⟨Finset.range 10,{0}⟩,by decide,?_,by decide⟩
  rw [ratio (by decide),show exclusiveCount ⟨Finset.range 10,{0}⟩ = 9 by decide,
    show unionSize ⟨Finset.range 10,{0}⟩ = 10 by decide]
  norm_num

end Research.Regulation.PatternSeparation
