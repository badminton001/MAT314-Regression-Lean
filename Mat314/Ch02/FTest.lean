import Mat314.Ch02.Anova
import Mathlib.Analysis.Real.Sqrt

/-!
# 检验统计量

斜率的 t 检验统计量与回归的 F 检验统计量满足 `t₀² = F₀`。
-/

namespace Mat314

variable {n : ℕ}

/-- 斜率的 t 统计量：`t₀ = β̂₁ / √(MS_Res / Sₓₓ)`。 -/
noncomputable def t0 (x y : Fin n → ℝ) : ℝ := beta1Hat x y / Real.sqrt (MSRes x y / Sxx x)

/-- 回归的 F 统计量：`F₀ = SS_R / MS_Res`。 -/
noncomputable def F0 (x y : Fin n → ℝ) : ℝ := SSR x y / MSRes x y

/-- `t₀² = F₀`。 -/
theorem t0_sq_eq_F0 (x y : Fin n → ℝ) (hS : 0 < Sxx x) (hM : 0 < MSRes x y) :
    t0 x y ^ 2 = F0 x y := by
  have hpos : 0 < MSRes x y / Sxx x := div_pos hM hS
  have h1 : beta1Hat x y ^ 2 * Sxx x = SSR x y := by
    rw [SSR_eq x y (ne_of_gt hS), sq, mul_assoc, beta1Hat_mul_Sxx x y (ne_of_gt hS)]
  rw [t0, div_pow, Real.sq_sqrt (le_of_lt hpos), F0, ← h1]
  field_simp

end Mat314
