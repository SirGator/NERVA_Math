module

public import Research.Generalization.PerceptualInvariance

@[expose] public section

namespace Research.Generalization.PredictiveDynamics

variable {S A Y : Type*}

/-- The motor copy can disambiguate states only up to the fibres of
the joint history and action observation. -/
theorem exact_forecast_iff [Nonempty Y] {H : Type*} (history : S → H) (next : S → A → Y) :
    (∃ f : H × A → Y, ∀ p : S × A, f (history p.1, p.2) = next p.1 p.2) ↔
    ∀ x y, history x = history y → ∀ a, next x a = next y a := by
  rw [decoder_iff (fun p : S × A => (history p.1, p.2)) (fun p => next p.1 p.2)]
  constructor
  · exact fun h x y e a => h (x,a) (y,a) (by simp [e])
  · rintro h ⟨x, a⟩ ⟨y, b⟩ eq
    obtain ⟨same, rfl⟩ := Prod.mk.inj eq
    exact h x y same a

/-- Two possible futures more than 2ε apart force a prediction error.
No update rule is assumed. The distance is an external measurement. -/
theorem ambiguity_radius [MetricSpace Y] {u v : Y} (p : Y) {ε : ℝ} (apart : 2*ε < dist u v) :
    ε < dist u p ∨ ε < dist v p := by
  by_contra! h
  have tri := dist_triangle u p v
  rw [dist_comm p v] at tri
  linarith [h.1, h.2]

theorem midpoint_attains_bound (u v : ℝ) :
    dist u ((u+v)/2) = dist u v / 2 ∧ dist v ((u+v)/2) = dist u v / 2 := by
  simp only [Real.dist_eq]
  rw [show u - (u+v)/2 = (u-v)/2 by ring, show v - (u+v)/2 = -(u-v)/2 by ring,
      abs_div, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact ⟨rfl, rfl⟩

end Research.Generalization.PredictiveDynamics
