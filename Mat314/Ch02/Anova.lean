/-
# 平方和分解与判定系数

`SS_T = SS_Res + SS_R`、`SS_R = β̂₁Sₓᵧ`，以及 `R²` 的表达式与值域。
-/
import Mat314.Ch02.Residuals

namespace Mat314

open Finset

variable {n : ℕ}

/-- 平方和分解 `SS_T = SS_Res + SS_R`。

关键一步是交叉项 `∑ eᵢ(ŷᵢ - ȳ) = ∑ ŷᵢeᵢ - ȳ∑eᵢ = 0`，即性质 5 与性质 1。 -/
lemma anova_decomp (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    SST y = SSRes x y + SSR x y := by
  have hpt : ∀ i : Fin n, y i - ybar y = resid x y i + (fitted x y i - ybar y) := by
    intro i; simp only [resid]; ring
  have hcross : ∑ i, resid x y i * (fitted x y i - ybar y) = 0 := by
    have h1 : ∑ i, resid x y i * (fitted x y i - ybar y)
        = ∑ i, fitted x y i * resid x y i - ybar y * ∑ i, resid x y i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, sum_fitted_mul_resid x y hn hS, sum_resid_eq_zero x y hn]
    ring
  have hexp : ∀ i : Fin n, (resid x y i + (fitted x y i - ybar y)) ^ 2
      = resid x y i ^ 2 + 2 * (resid x y i * (fitted x y i - ybar y))
        + (fitted x y i - ybar y) ^ 2 := by
    intro i; ring
  calc SST y = ∑ i, (resid x y i + (fitted x y i - ybar y)) ^ 2 := by
        rw [SST]; exact Finset.sum_congr rfl fun i _ => by rw [hpt i]
    _ = ∑ i, resid x y i ^ 2 + 2 * ∑ i, resid x y i * (fitted x y i - ybar y)
          + ∑ i, (fitted x y i - ybar y) ^ 2 := by
        rw [Finset.sum_congr rfl fun i _ => hexp i, Finset.sum_add_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = SSRes x y + SSR x y := by
        rw [hcross, SSRes, SSR]
        ring

/-- `∑ᵢ (ŷᵢ - ȳ)² = β̂₁ Sₓᵧ`。

用 `ŷᵢ - ȳ = β̂₁(xᵢ - x̄)`，于是 `SS_R = β̂₁²Sₓₓ = β̂₁·(β̂₁Sₓₓ) = β̂₁Sₓᵧ`。 -/
lemma SSR_eq (x y : Fin n → ℝ) (hS : Sxx x ≠ 0) :
    SSR x y = beta1Hat x y * Sxy x y := by
  have hpt : ∀ i : Fin n, fitted x y i - ybar y = beta1Hat x y * (x i - xbar x) := by
    intro i; simp only [fitted, beta0Hat]; ring
  have hsq : ∑ i, (beta1Hat x y * (x i - xbar x)) ^ 2 = beta1Hat x y ^ 2 * Sxx x := by
    rw [Sxx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  calc SSR x y = ∑ i, (beta1Hat x y * (x i - xbar x)) ^ 2 := by
        rw [SSR]; exact Finset.sum_congr rfl fun i _ => by rw [hpt i]
    _ = beta1Hat x y ^ 2 * Sxx x := hsq
    _ = beta1Hat x y * Sxy x y := by
        rw [← beta1Hat_mul_Sxx x y hS]; ring

/-- `R² = 1 - SS_Res/SS_T`。 -/
lemma R2_eq (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) (hT : SST y ≠ 0) :
    R2 x y = 1 - SSRes x y / SST y := by
  have hdec := anova_decomp x y hn hS
  have h : SSR x y = SST y - SSRes x y := by linarith
  rw [R2, h, sub_div, div_self hT]

/-- `0 ≤ R² ≤ 1`。需要 `SS_T > 0`，即响应值不全相等。 -/
lemma R2_bounds (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) (hT : 0 < SST y) :
    0 ≤ R2 x y ∧ R2 x y ≤ 1 := by
  have hdec := anova_decomp x y hn hS
  have h1 : 0 ≤ SSRes x y := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : 0 ≤ SSR x y := Finset.sum_nonneg fun i _ => sq_nonneg _
  constructor
  · rw [R2]; exact div_nonneg h2 (le_of_lt hT)
  · rw [R2, div_le_one hT]; linarith

end Mat314
