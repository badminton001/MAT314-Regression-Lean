import Mat314.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# 过原点的回归

无截距模型的最小二乘估计、平方和分解，以及 `∑ᵢ eᵢ ≠ 0` 与 `R₀² < 0` 的反例。
-/

namespace Mat314

open Finset

variable {n : ℕ}

/-- 无截距模型的斜率估计：`β̂₁ = ∑ᵢ xᵢyᵢ / ∑ᵢ xᵢ²`。 -/
noncomputable def beta1Hat0 (x y : Fin n → ℝ) : ℝ := (∑ i, x i * y i) / (∑ i, x i ^ 2)

/-- 无截距模型的拟合值：`ŷᵢ = β̂₁xᵢ`。 -/
noncomputable def fitted0 (x y : Fin n → ℝ) (i : Fin n) : ℝ := beta1Hat0 x y * x i

/-- 无截距模型的残差：`eᵢ = yᵢ - ŷᵢ`。 -/
noncomputable def resid0 (x y : Fin n → ℝ) (i : Fin n) : ℝ := y i - fitted0 x y i

/-- 无截距模型的残差平方和：`SS_Res = ∑ᵢ eᵢ²`。 -/
noncomputable def SSRes0 (x y : Fin n → ℝ) : ℝ := ∑ i, resid0 x y i ^ 2

/-- 无截距模型的判定系数：`R₀² = 1 - SS_Res / SS_T`。 -/
noncomputable def R0sq (x y : Fin n → ℝ) : ℝ := 1 - SSRes0 x y / SST y

/-- 无截距模型的正规方程：`∑ᵢ xᵢeᵢ = 0`。 -/
lemma sum_x_resid0_eq_zero (x y : Fin n → ℝ) (h : ∑ i, x i ^ 2 ≠ 0) :
    ∑ i, x i * resid0 x y i = 0 := by
  have h1 : ∑ i, x i * resid0 x y i = ∑ i, (x i * y i - beta1Hat0 x y * x i ^ 2) :=
    Finset.sum_congr rfl fun i _ => by simp only [resid0, fitted0]; ring
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, beta1Hat0]
  field_simp
  ring

/-- 无截距模型下拟合值与残差正交：`∑ᵢ ŷᵢeᵢ = 0`。 -/
lemma sum_fitted0_mul_resid0 (x y : Fin n → ℝ) (h : ∑ i, x i ^ 2 ≠ 0) :
    ∑ i, fitted0 x y i * resid0 x y i = 0 := by
  have h1 : ∑ i, fitted0 x y i * resid0 x y i = ∑ i, beta1Hat0 x y * (x i * resid0 x y i) :=
    Finset.sum_congr rfl fun i _ => by simp only [fitted0]; ring
  rw [h1, ← Finset.mul_sum, sum_x_resid0_eq_zero x y h]
  ring

/-- 无截距模型的平方和分解：`∑ᵢ yᵢ² = ∑ᵢ ŷᵢ² + SS_Res`。 -/
theorem anova_no_intercept (x y : Fin n → ℝ) (h : ∑ i, x i ^ 2 ≠ 0) :
    ∑ i, y i ^ 2 = ∑ i, fitted0 x y i ^ 2 + SSRes0 x y := by
  have hexp : ∑ i, y i ^ 2
      = ∑ i, (fitted0 x y i ^ 2 + 2 * (fitted0 x y i * resid0 x y i) + resid0 x y i ^ 2) :=
    Finset.sum_congr rfl fun i _ => by simp only [resid0]; ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_fitted0_mul_resid0 x y h, SSRes0]
  ring

/-! ### 反例 -/

/-- 反例：无截距模型下残差之和可以非零。 -/
theorem exists_sum_resid0_pos : ∃ (x y : Fin 2 → ℝ), 0 < ∑ i, resid0 x y i := by
  refine ⟨![1, 2], ![10, 1], ?_⟩
  simp [resid0, fitted0, beta1Hat0, Fin.sum_univ_two]
  norm_num

/-- 反例：无截距模型下 `R₀²` 可以为负。 -/
theorem exists_R0sq_neg : ∃ (x y : Fin 2 → ℝ), R0sq x y < 0 := by
  refine ⟨![1, 2], ![10, 1], ?_⟩
  simp [R0sq, SSRes0, SST, Sxx, xbar, resid0, fitted0, beta1Hat0, Fin.sum_univ_two]
  norm_num

end Mat314
