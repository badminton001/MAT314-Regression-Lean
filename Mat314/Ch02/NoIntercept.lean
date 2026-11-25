/-
# 过原点的回归

无截距模型的估计量与平方和分解，以及 `∑eᵢ ≠ 0`、`R₀² < 0` 两个反例。
-/
import Mat314.Ch02.Anova
import Mathlib.Data.Fin.VecNotation

namespace Mat314

open Finset

variable {n : ℕ}

/-- 无截距模型的斜率估计 `β̂₁ = ∑xᵢyᵢ / ∑xᵢ²`。 -/
noncomputable def beta1Hat0 (x y : Fin n → ℝ) : ℝ := (∑ i, x i * y i) / (∑ i, x i ^ 2)

/-- 无截距模型的拟合值 `ŷᵢ = β̂₁xᵢ`。 -/
noncomputable def fitted0 (x y : Fin n → ℝ) (i : Fin n) : ℝ := beta1Hat0 x y * x i

/-- 无截距模型的残差。 -/
noncomputable def resid0 (x y : Fin n → ℝ) (i : Fin n) : ℝ := y i - fitted0 x y i

/-- 无截距模型的残差平方和。 -/
noncomputable def SSRes0 (x y : Fin n → ℝ) : ℝ := ∑ i, resid0 x y i ^ 2

/-- 无截距模型的残差均方 `MS_Res = SS_Res/(n-1)`。 -/
noncomputable def MSRes0 (x y : Fin n → ℝ) : ℝ := SSRes0 x y / ((n : ℝ) - 1)

/-- 无截距模型的判定系数 `R₀² = 1 - SS_Res/SS_T`。 -/
noncomputable def R0sq (x y : Fin n → ℝ) : ℝ := 1 - SSRes0 x y / SST y

/-- 无截距模型的正规方程：`∑ᵢ xᵢeᵢ = 0`。 -/
lemma sum_x_resid0_eq_zero (x y : Fin n → ℝ) (h : ∑ i, x i ^ 2 ≠ 0) :
    ∑ i, x i * resid0 x y i = 0 := by
  have hterm : ∀ i : Fin n, x i * resid0 x y i
      = x i * y i - beta1Hat0 x y * x i ^ 2 := by
    intro i; simp only [resid0, fitted0]; ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, ← Finset.mul_sum,
    beta1Hat0]
  field_simp
  ring

/-- 无截距模型下拟合值与残差正交：`∑ᵢ ŷᵢeᵢ = 0`。 -/
lemma sum_fitted0_mul_resid0 (x y : Fin n → ℝ) (h : ∑ i, x i ^ 2 ≠ 0) :
    ∑ i, fitted0 x y i * resid0 x y i = 0 := by
  have hpt : ∀ i : Fin n, fitted0 x y i * resid0 x y i
      = beta1Hat0 x y * (x i * resid0 x y i) := by
    intro i; simp only [fitted0]; ring
  rw [Finset.sum_congr rfl fun i _ => hpt i, ← Finset.mul_sum, sum_x_resid0_eq_zero x y h]
  ring

/-- 无截距模型的平方和分解 `∑yᵢ² = ∑ŷᵢ² + SS_Res`。 -/
lemma anova_no_intercept (x y : Fin n → ℝ) (h : ∑ i, x i ^ 2 ≠ 0) :
    ∑ i, y i ^ 2 = ∑ i, fitted0 x y i ^ 2 + SSRes0 x y := by
  have hpt : ∀ i : Fin n, y i = fitted0 x y i + resid0 x y i := by
    intro i; simp only [resid0]; ring
  have hcross : ∑ i, fitted0 x y i * resid0 x y i = 0 := sum_fitted0_mul_resid0 x y h
  have hexp : ∀ i : Fin n, (fitted0 x y i + resid0 x y i) ^ 2
      = fitted0 x y i ^ 2 + 2 * (fitted0 x y i * resid0 x y i) + resid0 x y i ^ 2 := by
    intro i; ring
  calc ∑ i, y i ^ 2 = ∑ i, (fitted0 x y i + resid0 x y i) ^ 2 := by
        exact Finset.sum_congr rfl fun i _ => by rw [hpt i]
    _ = ∑ i, fitted0 x y i ^ 2 + 2 * ∑ i, fitted0 x y i * resid0 x y i
          + ∑ i, resid0 x y i ^ 2 := by
        rw [Finset.sum_congr rfl fun i _ => hexp i, Finset.sum_add_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ i, fitted0 x y i ^ 2 + SSRes0 x y := by
        rw [hcross, SSRes0]; ring

/-! ### 两处反例

取 `x = (1,2)`、`y = (10,1)`：`β̂₁ = (1·10 + 2·1)/(1 + 4) = 12/5`，
残差为 `(38/5, -19/5)`。
-/

/-- 反例：无截距模型下 `∑eᵢ ≠ 0`。 -/
theorem exists_sum_resid0_pos : ∃ (x y : Fin 2 → ℝ), 0 < ∑ i, resid0 x y i := by
  refine ⟨![1, 2], ![10, 1], ?_⟩
  simp [resid0, fitted0, beta1Hat0, Fin.sum_univ_two]
  norm_num

/-- 反例：无截距模型下 `R₀²` 可以为负。 -/
theorem exists_R0sq_neg : ∃ (x y : Fin 2 → ℝ), R0sq x y < 0 := by
  refine ⟨![1, 2], ![10, 1], ?_⟩
  simp [R0sq, SSRes0, SST, ybar, resid0, fitted0, beta1Hat0, Fin.sum_univ_two]
  norm_num

end Mat314
