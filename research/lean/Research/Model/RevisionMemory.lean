import Research.Model.EventMemory

/-!
Switch from the first proposal only on a strict improvement above a toll.
Acceptance instead uses an inclusive threshold. All scores are rational.
The calibration results are finite-sample statements for fixed readouts.
-/
namespace Research.RevisionMemory

variable {I A : Type}

/-- The changed cases at a strict revision threshold. -/
def moved (pool : Finset I) (gain : I → ℚ) (t : ℚ) :=
  pool.filter fun i => t < gain i

def cuts (pool : Finset I) (gain : I → ℚ) : Finset ℚ :=
  insert 0 ((pool.image gain).filter fun d => 0 ≤ d)

theorem moved_antitone (pool : Finset I) (gain : I → ℚ) {s t : ℚ} (h : s ≤ t) :
    moved pool gain t ⊆ moved pool gain s := by
  intro i hi
  obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hm,h.trans_lt hg⟩

theorem finite_sweep (pool : Finset I) (gain : I → ℚ) (t : ℚ) (ht : 0 ≤ t) :
    ∃ b ∈ cuts pool gain, b ≤ t ∧ moved pool gain b = moved pool gain t := by
  let c := (cuts pool gain).filter (· ≤ t)
  have hc : c.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp [cuts],ht⟩⟩
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image c id hc
  obtain ⟨hin,hbt⟩ := Finset.mem_filter.mp hb
  refine ⟨b,hin,hbt,Finset.Subset.antisymm ?_ (moved_antitone pool gain hbt)⟩
  intro i hi
  obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hm,?_⟩
  by_contra! h
  have hb₀ : 0 ≤ b := hmax 0 (Finset.mem_filter.mpr ⟨by simp [cuts],ht⟩)
  have hcut : gain i ∈ cuts pool gain :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨i,hm,rfl⟩,hb₀.trans hg.le⟩)
  exact (not_lt.mpr (hmax _ (Finset.mem_filter.mpr ⟨hcut,h⟩))) hg

theorem best_sweep (pool : Finset I) (gain : I → ℚ) (utility : Finset I → ℤ) :
    ∃ b ∈ cuts pool gain, 0 ≤ b ∧ ∀ t, 0 ≤ t →
      utility (moved pool gain t) ≤ utility (moved pool gain b) := by
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image (cuts pool gain)
    (fun s => utility (moved pool gain s)) ⟨0,by simp [cuts]⟩
  have hn : 0 ≤ b := by
    rcases Finset.mem_insert.mp hb with rfl | h
    · exact le_rfl
    · exact (Finset.mem_filter.mp h).2
  refine ⟨b,hb,hn,?_⟩
  intro t ht
  obtain ⟨a,ha,_,he⟩ := finite_sweep pool gain t ht
  rw [← he]
  exact hmax a ha

def guard (harm : Finset I) (gain : I → ℚ) : ℚ :=
  (insert 0 (harm.image gain)).max' ⟨0,by simp⟩

theorem guard_nonneg (harm : Finset I) (gain : I → ℚ) : 0 ≤ guard harm gain :=
  Finset.le_max' _ _ (by simp)

theorem guard_iff (harm : Finset I) (gain : I → ℚ) (t : ℚ) :
    guard harm gain ≤ t ↔ 0 ≤ t ∧ ∀ i ∈ harm, gain i ≤ t := by
  constructor
  · intro h
    refine ⟨(guard_nonneg harm gain).trans h,?_⟩
    intro i hi
    exact le_trans (Finset.le_max' _ _
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,hi,rfl⟩))) h
  · rintro ⟨h,hb⟩
    apply Finset.max'_le
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hmem
    · exact h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hmem
    exact hb i hi

theorem guard_preserves (harm : Finset I) (gain : I → ℚ) :
    moved harm gain (guard harm gain) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hi
  exact (not_lt.mpr (((guard_iff harm gain _).mp le_rfl).2 i hm)) hg

theorem maximal_safe_revision (pool harm : Finset I) (gain : I → ℚ) {t : ℚ} (ht : 0 ≤ t)
    (hs : moved harm gain t = ∅) :
    moved pool gain t ⊆ moved pool gain (guard harm gain) := by
  apply moved_antitone
  refine (guard_iff harm gain _).mpr ⟨ht,?_⟩
  intro i hi
  by_contra! h
  have hmem : i ∈ moved harm gain t := Finset.mem_filter.mpr ⟨hi,h⟩
  simp [hs] at hmem

theorem all_repairs_iff (good harm : Finset I) (gain : I → ℚ) :
    (∃ t, 0 ≤ t ∧ moved harm gain t = ∅ ∧ moved good gain t = good) ↔
      ∀ i ∈ good, guard harm gain < gain i := by
  constructor
  · rintro ⟨t,ht,hs,hg⟩ i hi
    have h := maximal_safe_revision good harm gain ht hs
    rw [hg] at h
    exact (Finset.mem_filter.mp (h hi)).2
  · intro h
    refine ⟨_,guard_nonneg harm gain,guard_preserves harm gain,?_⟩
    exact Finset.Subset.antisymm (Finset.filter_subset _ _)
      (fun i hi => Finset.mem_filter.mpr ⟨hi,h i hi⟩)

theorem interference {gain : I → ℚ} {i j : I} (h : gain i ≤ gain j) (t : ℚ) :
    ¬ (t < gain i ∧ gain j ≤ t) := by
  exact fun ⟨hi,hj⟩ => (not_lt.mpr (h.trans hj)) hi

/- Raising the old value by the toll encodes the revision rule.
    Old wins ties against alternatives. A new certified winner is strict. -/
variable [DecidableEq A]
def biased (s : A → ℚ) (old : A) (t : ℚ) (i : A) :=
  s i + if i = old then t else 0

def win (s : A → ℚ) (i : A) : Prop := ∀ j, j ≠ i → s j < s i
def hold (s : A → ℚ) (i : A) : Prop := ∀ j, s j ≤ s i
def nearby (e : ℚ) (s r : A → ℚ) : Prop := ∀ i, |r i - s i| ≤ e

theorem hold_iff (s : A → ℚ) (old : A) (t : ℚ) :
    hold (biased s old t) old ↔ ∀ j, j ≠ old → s j - s old ≤ t := by
  constructor
  · intro h j hj
    have h' := h j
    simp [biased,hj] at h'
    linarith
  · intro h j
    by_cases hj : j = old
    · exact hj ▸ le_rfl
    · simp [biased,hj]
      linarith [h j hj]

theorem switch_iff (s : A → ℚ) {old i : A} (h : i ≠ old) (t : ℚ) :
    win (biased s old t) i ↔
      t < s i - s old ∧ ∀ j, j ≠ i → j ≠ old → s j < s i := by
  constructor
  · intro hw
    constructor
    · have h' := hw old (Ne.symm h)
      simp [biased,h] at h'
      linarith
    · intro j hj ho
      simpa [biased,h,ho] using hw j hj
  · rintro ⟨hl,hr⟩ j hj
    by_cases ho : j = old
    · subst j
      simp [biased,h]
      linarith
    · simpa [biased,h,ho] using hr j hj ho

theorem toll_near {s r : A → ℚ} {e : ℚ} (h : nearby e s r) (old : A) (t : ℚ) :
    nearby e (biased s old t) (biased r old t) := by
  intro i
  simpa [biased] using h i

def adverse (s : A → ℚ) (i : A) (e : ℚ) (j : A) := s j + if j = i then -e else e

theorem adverse_near (s : A → ℚ) (i : A) {e : ℚ} (he : 0 ≤ e) :
    nearby e s (adverse s i e) := by
  intro j
  unfold adverse
  split <;> simp [abs_of_nonneg he]

theorem worst_diff (s : A → ℚ) (old i j : A) (t e : ℚ) (h : j ≠ i) :
    biased (adverse s i e) old t i - biased (adverse s i e) old t j =
    biased s old t i - biased s old t j - 2*e := by
  simp only [biased,adverse,ite_true,ite_eq_right h]
  ring

omit [DecidableEq A] in
theorem diff_lower {s r : A → ℚ} {e : ℚ} (h : nearby e s r) (i j : A) :
    s i - s j - 2*e ≤ r i - r j := by
  linarith [(abs_le.mp (h i)).1,(abs_le.mp (h j)).2]

theorem robust_switch (s : A → ℚ) (old i : A) (t : ℚ) {e : ℚ} (he : 0 ≤ e) :
    (∀ r, nearby e s r → win (biased r old t) i) ↔
      ∀ j, j ≠ i → 2*e < biased s old t i - biased s old t j := by
  constructor
  · intro h j hj
    have ht := sub_pos.mpr (h _ (adverse_near s i he) j hj)
    rw [worst_diff s old i j t e hj] at ht
    linarith
  · intro h r hr j hj
    have hd := diff_lower (toll_near hr old t) i j
    linarith [h j hj]

theorem robust_keep (s : A → ℚ) (old : A) (t : ℚ) {e : ℚ} (he : 0 ≤ e) :
    (∀ r, nearby e s r → hold (biased r old t) old) ↔
      ∀ j, j ≠ old → s j - s old + 2*e ≤ t := by
  constructor
  · intro h j hj
    have ht := (hold_iff _ _ _).mp (h _ (adverse_near s old he)) j hj
    simp [adverse,hj] at ht
    linarith
  · intro h r hr
    apply (hold_iff _ _ _).mpr
    intro j hj
    linarith [h j hj,diff_lower hr old j]

theorem tied_old (s : A → ℚ) (old i : A) (h : i ≠ old) (t : ℚ)
    (ht : s i - s old = t) : ¬ win (biased s old t) i := by
  intro hw
  exact lt_irrefl t (ht ▸ ((switch_iff s h t).mp hw).1)

theorem tied_new :
    ∃ (s : Fin 3 → ℚ), ¬ hold (biased s 0 0) 0 ∧
        ¬ win (biased s 0 0) 1 ∧ ¬ win (biased s 0 0) 2 := by
  refine ⟨fun i => if i = 0 then 0 else 1,?_⟩
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have := h 1
    norm_num [biased] at this
  · have := h 2 (by decide)
    norm_num [biased] at this
  · have := h 1 (by decide)
    norm_num [biased] at this

def accepted (pool : Finset I) (v : I → ℚ) (t : ℚ) := pool.filter fun i => t ≤ v i
def above (pool : Finset I) (v : I → ℚ) (t : ℚ) := pool.filter fun i => t < v i

def Critical (pool : Finset I) (v : I → ℚ) (k : ℕ) (b : ℚ) :=
  (above pool v b).card < k ∧ k ≤ (accepted pool v b).card

theorem accept_antitone (pool : Finset I) (v : I → ℚ) {a b : ℚ} (h : a ≤ b) :
    accepted pool v b ⊆ accepted pool v a := by
  intro i hi
  obtain ⟨hm,hv⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hm,h.trans hv⟩

theorem quota_iff {pool : Finset I} {v : I → ℚ} {k : ℕ} {b : ℚ}
    (h : Critical pool v k b) (t : ℚ) : k ≤ (accepted pool v t).card ↔ t ≤ b := by
  constructor
  · intro hn
    by_contra! hbt
    apply (not_le.mpr h.1)
    apply le_trans hn
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hm,hv⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hm,hbt.trans_le hv⟩
  · intro ht
    exact h.2.trans (Finset.card_le_card (accept_antitone pool v ht))

theorem critical_unique {pool : Finset I} {v : I → ℚ} {k : ℕ} {a b : ℚ}
    (ha : Critical pool v k a) (hb : Critical pool v k b) : a = b :=
  le_antisymm ((quota_iff hb a).mp ha.2) ((quota_iff ha b).mp hb.2)

theorem fewest_unsupported {pool : Finset I} {v : I → ℚ} {k : ℕ} {b t : ℚ}
    (h : Critical pool v k b) (other : Finset I) (ht : k ≤ (accepted pool v t).card) :
    accepted other v b ⊆ accepted other v t :=
  accept_antitone other v ((quota_iff h t).mp ht)

theorem ceiling_three_quarters (n m : ℕ) : (3*n+3)/4 ≤ m ↔ 3*n ≤ 4*m := by
  omega

variable [DecidableEq I]

/-- Every rejected member of the finite pool has at least k strictly
    higher peers from that pool. Ties are accepted. -/
theorem rank_budget (pool lost : Finset I) (v : I → ℚ) (k : ℕ)
    (hk : k ≤ pool.card) (hs : lost ⊆ pool)
    (hr : ∀ i ∈ lost, k ≤ (above pool v (v i)).card) :
    lost.card + k ≤ pool.card := by
  by_cases hn : lost.Nonempty
  · obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image lost v hn
    have hd : Disjoint lost (above pool v (v i)) := by
      apply Finset.disjoint_left.mpr
      intro j hj hu
      exact (not_lt.mpr (hmax j hj)) (Finset.mem_filter.mp hu).2
    have sub : lost ∪ above pool v (v i) ⊆ pool :=
      Finset.union_subset hs (Finset.filter_subset _ _)
    have hc := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint hd] at hc
    exact le_trans (Nat.add_le_add_left (hr i hi) lost.card) hc
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simpa

def refused (pool : Finset I) (v b : I → ℚ) := pool.filter fun i => v i < b i

theorem leave_one_out (pool : Finset I) (v b : I → ℚ) (k : ℕ)
    (hk : k ≤ pool.card)
    (h : ∀ i ∈ pool, k ≤ (accepted (pool.erase i) v (b i)).card) :
    (refused pool v b).card + k ≤ pool.card := by
  apply rank_budget pool _ v k hk (Finset.filter_subset _ _)
  intro i hi
  obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hi
  apply (h i hm).trans
  apply Finset.card_le_card
  intro j hj
  obtain ⟨he,hv⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase he,hb.trans_le hv⟩

theorem adjusted_quota (pool : Finset I) (v b : I → ℚ)
    (h : ∀ i ∈ pool, 3 * pool.card ≤ 4 * (accepted (pool.erase i) v (b i)).card) :
    4 * (refused pool v b).card ≤ pool.card := by
  have hc := leave_one_out pool v b ((3*pool.card+3)/4) (by omega)
    (fun i hi => (ceiling_three_quarters _ _).mpr (h i hi))
  omega

omit [DecidableEq I] in
theorem critical_attained {pool : Finset I} {v : I → ℚ} {k : ℕ} {b : ℚ}
    (h : Critical pool v k b) : ∃ i ∈ pool, v i = b := by
  by_contra! hn
  have sub : accepted pool v b ⊆ above pool v b := by
    intro i hi
    obtain ⟨hm,hv⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hm,lt_of_le_of_ne hv (Ne.symm (hn i hm))⟩
  exact (not_le.mpr h.1) (h.2.trans (Finset.card_le_card sub))

theorem distribution_shift :
    ∃ (v : Bool → ℚ), Critical {true} v 1 1 ∧ accepted {false} v 1 = ∅ := by
  refine ⟨fun i => if i then 1 else 0,?_⟩
  norm_num [Critical,accepted,above]
  exact ⟨true,by simp⟩

/- Thresholds can depend on calibration data. For a fixed scoring
    function each nonempty acceptance set has an observed cutoff. -/
omit [DecidableEq I] in
theorem finite_acceptance {pool : Finset I} {v : I → ℚ} {t : ℚ}
    (h : (accepted pool v t).Nonempty) :
    ∃ i ∈ pool, t ≤ v i ∧ accepted pool v (v i) = accepted pool v t := by
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image _ v h
  obtain ⟨hm,hv⟩ := Finset.mem_filter.mp hi
  refine ⟨i,hm,hv,Finset.Subset.antisymm (accept_antitone _ _ hv) ?_⟩
  exact fun j hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,hmin j hj⟩

/- Simultaneous questions. The relation flags potential conflicts and
   the two initial locations must be distinct. All comparisons use the
   independent suggestions, prior to suppressing any move. -/
def Separate (rel : I → I → Prop) (f g : I → A) (i : I) :=
  ∀ j, rel i j → f i ≠ f j → g i ≠ f j ∧ g i ≠ g j

def release (f g : I → A) (take : I → Bool) (i : I) := if take i then g i else f i

def Independent (rel : I → I → Prop) (f g : I → A) (ok : I → Prop) :=
  ∀ take : I → Bool, (∀ i, take i = true → ok i) →
    ∀ i j, rel i j → f i ≠ f j → release f g take i ≠ release f g take j

omit [DecidableEq A] [DecidableEq I] in
theorem separate_suffices (rel : I → I → Prop) (sym : ∀ i j, rel i j → rel j i)
    (f g : I → A) : Independent rel f g (Separate rel f g) := by
  intro take hok i j hr hne
  by_cases a : take i = true
  · obtain ⟨hb,hc⟩ := hok i a j hr hne
    by_cases b : take j = true
    · simpa [release,a,b] using hc
    · simpa [release,a,b] using hb
  · by_cases b : take j = true
    · simpa [release,a,b] using Ne.symm (hok j b i (sym i j hr) (Ne.symm hne)).1
    · simpa [release,a,b] using hne

omit [DecidableEq A] in
theorem vacant_necessary {rel : I → I → Prop} {f g : I → A} {ok : I → Prop}
    (h : Independent rel f g ok) {i j : I} (hi : ok i) (hr : rel i j)
    (hne : f i ≠ f j) : g i ≠ f j := by
  have hn : j ≠ i := fun e => hne (congrArg f e.symm)
  have he := h (fun k => decide (k = i)) (by simp [hi]) i j hr hne
  simpa [release,hn] using he

omit [DecidableEq A] in
theorem distinct_necessary {rel : I → I → Prop} {f g : I → A} {ok : I → Prop}
    (h : Independent rel f g ok) {i j : I} (hi : ok i) (hj : ok j) (hr : rel i j)
    (hne : f i ≠ f j) : g i ≠ g j := by
  have he := h (fun k => decide (k = i ∨ k = j)) (by
    intro k hk
    rcases of_decide_eq_true hk with rfl | rfl
    · exact hi
    · exact hj) i j hr hne
  simpa [release] using he

omit [DecidableEq A] in
theorem independent_iff (rel : I → I → Prop) (sym : ∀ i j, rel i j → rel j i)
    (f g : I → A) (ok : I → Prop) :
    Independent rel f g ok ↔ ∀ i j, rel i j → f i ≠ f j → ok i →
      g i ≠ f j ∧ (ok j → g i ≠ g j) := by
  constructor
  · exact fun h _ _ hr hn hi =>
      ⟨vacant_necessary h hi hr hn,fun hj => distinct_necessary h hi hj hr hn⟩
  · intro h take hk i j hr hn
    by_cases a : take i = true
    · obtain ⟨hb,hc⟩ := h i j hr hn (hk i a)
      by_cases b : take j = true
      · simpa [release,a,b] using hc (hk j b)
      · simpa [release,a,b] using hb
    · by_cases b : take j = true
      · simpa [release,a,b] using Ne.symm (h j i (sym i j hr) (Ne.symm hn) (hk j b)).1
      · simpa [release,a,b] using hn

omit [DecidableEq A] in
theorem maximal_if_distinct {rel : I → I → Prop} {f g : I → A} {ok : I → Prop}
    (h : Independent rel f g ok) (hg : ∀ i j, rel i j → f i ≠ f j → g i ≠ g j)
    (i : I) (hi : ok i) : Separate rel f g i :=
  fun j hr hn => ⟨vacant_necessary h hi hr hn,hg i j hr hn⟩

theorem two_competitors :
    ∃ (rel : Bool → Bool → Prop) (f g : Bool → ℕ),
      Independent rel f g (· = true) ∧ ¬ Separate rel f g true := by
  refine ⟨fun _ _ => True, fun i => if i then 1 else 0, fun _ => 2,?_,?_⟩
  · rw [independent_iff _ (fun _ _ _ => trivial)]
    intro i j _ h he
    cases i <;> cases j <;> simp_all
  · intro h
    exact (h false trivial (by decide)).2 rfl

end Research.RevisionMemory
