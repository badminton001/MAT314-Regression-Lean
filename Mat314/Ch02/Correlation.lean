/-
# 相关系数

样本相关系数 `r`，以及 `r² = R²`、`β̂₁ = r√(Sᵧᵧ/Sₓₓ)`。
-/
import Mat314.Ch02.Anova
import Mathlib.Analysis.Real.Sqrt

namespace Mat314

open Finset

variable {n : ℕ}

/-- 样本相关系数 `r = Sₓᵧ / √(Sₓₓ Sᵧᵧ)`。 -/
noncomputable def r (x y : Fin n → ℝ) : ℝ := Sxy x y / Real.sqrt (Sxx x * Syy y)

/-- 辅助恒等式：`√(Sₓₓ Sᵧᵧ) = Sₓₓ √(Sᵧᵧ/Sₓₓ)`（`Sₓₓ > 0`）。 -/
lemma sqrt_mul_eq (x y : Fin n → ℝ) (hSx : 0 < Sxx x) (hSy : 0 < Syy y) :
    Real.sqrt (Sxx x * Syy y) = Sxx x * Real.sqrt (Syy y / Sxx x) := by
  have h : Sxx x * Syy y = Sxx x ^ 2 * (Syy y / Sxx x) := by
    field_simp
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hSx)]

/-- `r² = R²`。 -/
lemma r_sq_eq_R2 (x y : Fin n → ℝ) (hSx : 0 < Sxx x) (hSy : 0 < Syy y) :
    r x y ^ 2 = R2 x y := by
  have hSST : SST y = Syy y := rfl
  have hSxne : Sxx x ≠ 0 := ne_of_gt hSx
  have hSyne : Syy y ≠ 0 := ne_of_gt hSy
  rw [r, div_pow, Real.sq_sqrt (le_of_lt (mul_pos hSx hSy)), R2, hSST,
    SSR_eq x y hSxne]
  field_simp [beta1Hat]
  rw [beta1Hat]
  field_simp

/-- `β̂₁ = r √(Sᵧᵧ/Sₓₓ)`：斜率与相关系数同号。 -/
lemma beta1Hat_eq_r_mul_sqrt (x y : Fin n → ℝ) (hSx : 0 < Sxx x) (hSy : 0 < Syy y) :
    beta1Hat x y = r x y * Real.sqrt (Syy y / Sxx x) := by
  have hprod := sqrt_mul_eq x y hSx hSy
  have hpos : 0 < Real.sqrt (Syy y / Sxx x) := Real.sqrt_pos.2 (div_pos hSy hSx)
  have hne : Real.sqrt (Syy y / Sxx x) ≠ 0 := ne_of_gt hpos
  have hSxne : Sxx x ≠ 0 := ne_of_gt hSx
  rw [r, beta1Hat, hprod]
  field_simp

end Mat314
