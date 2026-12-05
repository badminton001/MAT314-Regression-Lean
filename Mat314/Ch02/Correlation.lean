import Mat314.Ch02.Anova
import Mathlib.Analysis.Real.Sqrt

/-!
# 相关系数

样本相关系数 `r` 与判定系数、斜率估计量之间的关系：`r² = R²`、`β̂₁ = r√(Sᵧᵧ / Sₓₓ)`。
-/

namespace Mat314

variable {n : ℕ}

/-- 样本相关系数：`r = Sₓᵧ / √(SₓₓSᵧᵧ)`。 -/
noncomputable def r (x y : Fin n → ℝ) : ℝ := Sxy x y / Real.sqrt (Sxx x * Syy y)

/-- `√(SₓₓSᵧᵧ) = Sₓₓ√(Sᵧᵧ / Sₓₓ)`（`Sₓₓ > 0`、`Sᵧᵧ > 0`）。 -/
lemma sqrt_mul_eq (x y : Fin n → ℝ) (hSx : 0 < Sxx x) (hSy : 0 < Syy y) :
    Real.sqrt (Sxx x * Syy y) = Sxx x * Real.sqrt (Syy y / Sxx x) := by
  have h : Sxx x * Syy y = Sxx x ^ 2 * (Syy y / Sxx x) := by field_simp
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hSx)]

/-- `r² = R²`。 -/
theorem r_sq_eq_R2 (x y : Fin n → ℝ) (hSx : 0 < Sxx x) (hSy : 0 < Syy y) :
    r x y ^ 2 = R2 x y := by
  rw [r, div_pow, Real.sq_sqrt (le_of_lt (mul_pos hSx hSy)), R2, SSR_eq x y (ne_of_gt hSx),
    beta1Hat]
  field_simp

/-- `β̂₁ = r√(Sᵧᵧ / Sₓₓ)`。 -/
theorem beta1Hat_eq_r_mul_sqrt (x y : Fin n → ℝ) (hSx : 0 < Sxx x) (hSy : 0 < Syy y) :
    beta1Hat x y = r x y * Real.sqrt (Syy y / Sxx x) := by
  have hpos : 0 < Real.sqrt (Syy y / Sxx x) := Real.sqrt_pos.2 (div_pos hSy hSx)
  rw [r, beta1Hat, sqrt_mul_eq x y hSx hSy]
  field_simp

end Mat314
