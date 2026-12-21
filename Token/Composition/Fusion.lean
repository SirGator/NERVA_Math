import Token.Memory.Associative

namespace NERVA.Token

/-- A scaled residual has an exact linear perturbation. -/
theorem residual_perturbation (x y dx dy scale : ℝ) :
    (x + dx) + scale * (y + dy) - (x + scale * y) = dx + scale * dy := by
  ring

/-- Product fusion has a bilinear remainder beyond its local derivative. -/
theorem product_perturbation (x y dx dy : ℝ) :
    (x + dx) * (y + dy) - x * y = y * dx + x * dy + dx * dy := by
  ring

end NERVA.Token
