import Research.Model.RecruitedContextualCover

/-! # Lokal gelernte Verzögerungen aus beobachteten Nutzreizen -/

namespace Research.RecruitedLearnedRelay

/-- Der virtuelle Kontakt ist zulässig, wenn seine Ankunft strikt vor
der beobachteten Afferenz und noch im Bestätigungsfenster liegt. -/
def confirms (prefixAt candidate observation window : ℤ) : Prop :=
  prefixAt + candidate < observation ∧ observation < prefixAt + candidate + window

instance (prefixAt candidate observation window : ℤ) :
    Decidable (confirms prefixAt candidate observation window) :=
  inferInstanceAs (Decidable
    (prefixAt + candidate < observation ∧ observation < prefixAt + candidate + window))

def supportedDelays (grid : Finset ℤ) (prefixAt observation window : ℤ) : Finset ℤ :=
  grid.filter fun delay => confirms prefixAt delay observation window

/-- Liegt die beobachtete Nutzquelle strikt im Fenster, findet ein
hinreichend separiertes Raster genau die passende Verzögerung. -/
theorem separated_grid_identifies_arrival {grid : Finset ℤ} {prefixAt delay lead window : ℤ}
    (available : delay ∈ grid) (positive : 0 < lead) (bounded : lead < window)
    (separated : ∀ candidate ∈ grid, candidate ≠ delay →
      candidate + window ≤ delay ∨ delay + window ≤ candidate) :
    supportedDelays grid prefixAt (prefixAt + delay + lead) window = {delay} := by
  ext candidate
  simp only [supportedDelays, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨present, lower, upper⟩
    by_contra mismatch
    rcases separated candidate present mismatch with earlier | later <;> omega
  · rintro rfl
    exact ⟨available, by constructor <;> omega⟩

/-- Ein zu früh beobachteter Nutzreiz erzeugt keinen Kontakt, wenn
der gegenüberliegende Rasterabstand auch seinen Vorsprung abdeckt. -/
theorem earlier_payload_cannot_form_cross_route {grid : Finset ℤ}
    {prefixAt delay advance window : ℤ} (positive : 0 < advance)
    (separated : ∀ candidate ∈ grid, candidate ≠ delay →
      candidate + window + advance ≤ delay ∨ delay ≤ candidate) :
    supportedDelays grid prefixAt (prefixAt + delay - advance) window = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro candidate belongs
  obtain ⟨present, lower, upper⟩ := Finset.mem_filter.mp belongs
  by_cases same : candidate = delay
  · omega
  · rcases separated candidate present same with earlier | later <;> omega

/-- Ein gerade anwesender Nutzspike kann sich bei einer hinreichend
langen Kandidatenlaufzeit nicht als früherer Hinweis eintragen. -/
theorem recent_payload_cannot_supply_long_route {payloadAt observation candidate : ℤ}
    (tooRecent : observation - payloadAt ≤ candidate) (window : ℤ) :
    ¬ confirms payloadAt candidate observation window := by
  rintro ⟨earlier, _⟩
  omega

/-- Zwei ausreichend nahe Beobachtungen können dieselbe Laufzeit an
zwei Relais bestätigen. Getrennte lokale Zeitfenster allein schließen
diese doppelte Bindung nicht aus. -/
theorem shared_window_can_confirm_two_relays {grid : Finset ℤ}
    {prefixAt delay leadA leadB window : ℤ} (available : delay ∈ grid)
    (first : 0 < leadA ∧ leadA < window) (second : 0 < leadB ∧ leadB < window) :
    delay ∈ supportedDelays grid prefixAt (prefixAt + delay + leadA) window ∧
      delay ∈ supportedDelays grid prefixAt (prefixAt + delay + leadB) window := by
  constructor
  · exact Finset.mem_filter.mpr ⟨available, by constructor <;> omega⟩
  · exact Finset.mem_filter.mpr ⟨available, by constructor <;> omega⟩

/-- Bei Startgewicht null kann ein isolierter Anstieg unterhalb der
Schwelle bleiben, während zwei bestätigte Anstiege sie auch bei
Gewichtskappung erreichen. -/
theorem two_confirmations_can_cross_threshold {gain limit threshold : ℝ}
    (single : gain < threshold) (double : threshold ≤ gain + gain)
    (cap : threshold ≤ limit) :
    min limit gain < threshold ∧ threshold ≤ min limit (min limit gain + gain) := by
  have first : min limit gain = gain := min_eq_right (single.le.trans cap)
  rw [first]
  exact ⟨single, le_min cap double⟩

private def grid : Finset ℤ := {2400, 3700, 5100, 6700}
private def shifted : Finset ℤ := {3000, 4300, 5700, 7300}

/-- Das Versuchsraster wählt jeweils die passende Laufzeit. Der frühere
Nutzspike und das verschobene Raster liefern keinen Kandidaten. -/
theorem protocol_grid_and_controls (delay : ℤ) (available : delay ∈ grid) :
    supportedDelays grid 0 (delay + 70) 150 = {delay} ∧
    supportedDelays grid 0 (delay - 40) 150 = ∅ ∧
    supportedDelays shifted 0 (delay + 70) 150 = ∅ := by
  simp only [grid, Finset.mem_insert, Finset.mem_singleton] at available
  rcases available with same | same | same | same <;> subst delay <;> decide

end Research.RecruitedLearnedRelay
