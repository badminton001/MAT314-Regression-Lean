import Mat314.Ch02.Residuals

/-!
# 平方和分解与判定系数

`SS_T = SS_Res + SS_R`、`SS_R = β̂₁Sₓᵧ`，以及 `R²` 的等价表达式与取值范围。
-/

namespace Mat314

open Finset

variable {n : ℕ}

/-- 平方和分解：`SS_T = SS_Res + SS_R`。 -/
theorem anova_decomp (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    SST y = SSRes x y + SSR x y := by
  have hcross : ∑ i, resid x y i * (fitted x y i - ybar y) = 0 := by
    have h1 : ∑ i, resid x y i * (fitted x y i - ybar y)
        = ∑ i, fitted x y i * resid x y i - ybar y * ∑ i, resid x y i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, sum_fitted_mul_resid x y hn hS, sum_resid_eq_zero x y hn]
    ring
  have hexp : SST y = ∑ i, (resid x y i ^ 2 + 2 * (resid x y i * (fitted x y i - ybar y))
      + (fitted x y i - ybar y) ^ 2) :=
    Finset.sum_congr rfl fun i _ => by simp only [resid]; ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, SSRes, SSR]
  ring

/-- 回归平方和的计算式：`SS_R = β̂₁Sₓᵧ`。 -/
theorem SSR_eq (x y : Fin n → ℝ) (hS : Sxx x ≠ 0) :
    SSR x y = beta1Hat x y * Sxy x y := by
  have hsq : SSR x y = beta1Hat x y ^ 2 * Sxx x := by
    rw [SSR, Sxx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [fitted, beta0Hat]; ring
  rw [hsq, sq, mul_assoc, beta1Hat_mul_Sxx x y hS]

/-- `R² = 1 - SS_Res / SS_T`。 -/
theorem R2_eq (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) (hT : SST y ≠ 0) :
    R2 x y = 1 - SSRes x y / SST y := by
  have hdec := anova_decomp x y hn hS
  have h : SSR x y = SST y - SSRes x y := by linarith
  rw [R2, h, sub_div, div_self hT]

/-- 判定系数范围：`0 ≤ R² ≤ 1`（`SS_T > 0`）。 -/
theorem R2_bounds (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) (hT : 0 < SST y) :
    0 ≤ R2 x y ∧ R2 x y ≤ 1 := by
  have hdec := anova_decomp x y hn hS
  have h1 : 0 ≤ SSRes x y := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : 0 ≤ SSR x y := Finset.sum_nonneg fun i _ => sq_nonneg _
  constructor
  · rw [R2]; exact div_nonneg h2 (le_of_lt hT)
  · rw [R2, div_le_one hT]; linarith

end Mat314
