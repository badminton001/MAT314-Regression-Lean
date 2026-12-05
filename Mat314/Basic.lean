import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# 公共定义与求和恒等式

样本均值、校正平方和、简单线性回归最小二乘估计量、拟合值、残差及跨章复用的求和恒等式。
-/

namespace Mat314

open Finset

variable {n : ℕ}

/-! ### 基本定义 -/

/-- 样本均值 `x̄ = (∑ᵢ xᵢ) / n`。 -/
noncomputable def xbar (x : Fin n → ℝ) : ℝ := (∑ i, x i) / (n : ℝ)

/-- 响应变量的样本均值 `ȳ`。 -/
noncomputable abbrev ybar (y : Fin n → ℝ) : ℝ := xbar y

/-- 校正平方和 `Sₓₓ = ∑ᵢ (xᵢ - x̄)²`。 -/
noncomputable def Sxx (x : Fin n → ℝ) : ℝ := ∑ i, (x i - xbar x) ^ 2

/-- 校正交叉积 `Sₓᵧ = ∑ᵢ (xᵢ - x̄)(yᵢ - ȳ)`。 -/
noncomputable def Sxy (x y : Fin n → ℝ) : ℝ := ∑ i, (x i - xbar x) * (y i - ybar y)

/-- 校正平方和 `Sᵧᵧ = ∑ᵢ (yᵢ - ȳ)²`。 -/
noncomputable abbrev Syy (y : Fin n → ℝ) : ℝ := Sxx y

/-- 总平方和 `SS_T = ∑ᵢ (yᵢ - ȳ)²`。 -/
noncomputable abbrev SST (y : Fin n → ℝ) : ℝ := Sxx y

/-- 斜率估计量的线性组合系数 `cᵢ = (xᵢ - x̄) / Sₓₓ`。 -/
noncomputable def cSlope (x : Fin n → ℝ) (i : Fin n) : ℝ := (x i - xbar x) / Sxx x

/-- 斜率的最小二乘估计 `β̂₁ = Sₓᵧ / Sₓₓ`。 -/
noncomputable def beta1Hat (x y : Fin n → ℝ) : ℝ := Sxy x y / Sxx x

/-- 截距的最小二乘估计 `β̂₀ = ȳ - β̂₁x̄`。 -/
noncomputable def beta0Hat (x y : Fin n → ℝ) : ℝ := ybar y - beta1Hat x y * xbar x

/-- 拟合值 `ŷᵢ = β̂₀ + β̂₁xᵢ`。 -/
noncomputable def fitted (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  beta0Hat x y + beta1Hat x y * x i

/-- 残差 `eᵢ = yᵢ - ŷᵢ`。 -/
noncomputable def resid (x y : Fin n → ℝ) (i : Fin n) : ℝ := y i - fitted x y i

/-- 残差平方和 `SS_Res = ∑ᵢ eᵢ²`。 -/
noncomputable def SSRes (x y : Fin n → ℝ) : ℝ := ∑ i, resid x y i ^ 2

/-- 回归平方和 `SS_R = ∑ᵢ (ŷᵢ - ȳ)²`。 -/
noncomputable def SSR (x y : Fin n → ℝ) : ℝ := ∑ i, (fitted x y i - ybar y) ^ 2

/-- 残差均方 `MS_Res = SS_Res / (n - 2)`。 -/
noncomputable def MSRes (x y : Fin n → ℝ) : ℝ := SSRes x y / ((n : ℝ) - 2)

/-- 判定系数 `R² = SS_R / SS_T`。 -/
noncomputable def R2 (x y : Fin n → ℝ) : ℝ := SSR x y / SST y

/-! ### 求和恒等式 -/

/-- 常数的 `Fin n` 求和：`∑ᵢ c = n c`。 -/
lemma sum_const_real (c : ℝ) : ∑ _i : Fin n, c = (n : ℝ) * c := by
  simp [Finset.sum_const, nsmul_eq_mul]

/-- 离差之和为零：`∑ᵢ (xᵢ - x̄) = 0`。 -/
lemma sum_sub_xbar (x : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) : ∑ i, (x i - xbar x) = 0 := by
  rw [Finset.sum_sub_distrib, sum_const_real, xbar]
  field_simp
  ring

/-- `Sₓₓ = ∑ᵢ xᵢ(xᵢ - x̄)`。 -/
lemma Sxx_eq_sum_mul_sub (x : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    Sxx x = ∑ i, x i * (x i - xbar x) := by
  have key : Sxx x + xbar x * ∑ i, (x i - xbar x) = ∑ i, x i * (x i - xbar x) := by
    rw [Sxx, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← key, sum_sub_xbar x hn, mul_zero, add_zero]

/-- `Sₓₓ = ∑ᵢ xᵢ² - n x̄²`。 -/
lemma Sxx_eq (x : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    Sxx x = ∑ i, x i ^ 2 - (n : ℝ) * xbar x ^ 2 := by
  have hexp : Sxx x = ∑ i, (x i ^ 2 - 2 * xbar x * x i + xbar x ^ 2) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_const_real, xbar]
  field_simp
  ring

/-- `Sₓₓ` 的计算式：`Sₓₓ = ∑ᵢ xᵢ² - (∑ᵢ xᵢ)² / n`。 -/
theorem Sxx_eq' (x : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    Sxx x = ∑ i, x i ^ 2 - (∑ i, x i) ^ 2 / (n : ℝ) := by
  rw [Sxx_eq x hn, xbar]
  field_simp

/-- `Sₓᵧ = ∑ᵢ xᵢyᵢ - n x̄ȳ`。 -/
lemma Sxy_eq (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    Sxy x y = ∑ i, x i * y i - (n : ℝ) * xbar x * ybar y := by
  have hexp : Sxy x y = ∑ i, (x i * y i - xbar x * y i - ybar y * x i + xbar x * ybar y) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_const_real]
  simp only [ybar, xbar]
  field_simp
  ring

/-- `Sₓᵧ` 的计算式：`Sₓᵧ = ∑ᵢ xᵢyᵢ - (∑ᵢ xᵢ)(∑ᵢ yᵢ) / n`。 -/
theorem Sxy_eq' (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    Sxy x y = ∑ i, x i * y i - (∑ i, x i) * (∑ i, y i) / (n : ℝ) := by
  rw [Sxy_eq x y hn]
  simp only [ybar, xbar]
  field_simp

/-- `∑ᵢ xᵢ(yᵢ - ȳ) = Sₓᵧ`。 -/
lemma sum_x_mul_sub_ybar (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    ∑ i, x i * (y i - ybar y) = Sxy x y := by
  have key : ∑ i, x i * (y i - ybar y)
      = Sxy x y + xbar x * ∑ i, (y i - ybar y) := by
    rw [Sxy, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [key, sum_sub_xbar y hn, mul_zero, add_zero]

/-- 残差展开式：`eᵢ = (yᵢ - ȳ) - β̂₁(xᵢ - x̄)`。 -/
lemma resid_eq (x y : Fin n → ℝ) (i : Fin n) :
    resid x y i = (y i - ybar y) - beta1Hat x y * (x i - xbar x) := by
  simp only [resid, fitted, beta0Hat]
  ring

/-- `β̂₁Sₓₓ = Sₓᵧ`。 -/
lemma beta1Hat_mul_Sxx (x y : Fin n → ℝ) (hS : Sxx x ≠ 0) :
    beta1Hat x y * Sxx x = Sxy x y := by
  rw [beta1Hat]
  field_simp

/-- `β̂₁` 表示为观测值的线性组合：`β̂₁ = ∑ᵢ cᵢyᵢ`。 -/
theorem beta1Hat_eq_sum (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    beta1Hat x y = ∑ i, cSlope x i * y i := by
  have hzero : ∑ i, cSlope x i * ybar y = 0 := by
    rw [← Finset.sum_mul]
    simp only [cSlope]
    rw [← Finset.sum_div, sum_sub_xbar x hn, zero_div, zero_mul]
  have hsplit : ∑ i, cSlope x i * (y i - ybar y) = ∑ i, cSlope x i * y i := by
    have hexp : ∑ i, cSlope x i * (y i - ybar y)
        = ∑ i, (cSlope x i * y i - cSlope x i * ybar y) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, Finset.sum_sub_distrib, hzero, sub_zero]
  have hsum : ∑ i, cSlope x i * (y i - ybar y) = Sxy x y / Sxx x := by
    rw [Sxy, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by simp only [cSlope]; ring
  rw [beta1Hat, ← hsum, hsplit]

/-- 系数之和为零：`∑ᵢ cᵢ = 0`。 -/
lemma sum_cSlope_zero (x : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) : ∑ i, cSlope x i = 0 := by
  simp only [cSlope]
  rw [← Finset.sum_div, sum_sub_xbar x hn, zero_div]

/-- 系数与自变量内积为一：`∑ᵢ cᵢxᵢ = 1`。 -/
lemma sum_cSlope_mul_x (x : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    ∑ i, cSlope x i * x i = 1 := by
  have h : ∑ i, cSlope x i * x i = (∑ i, x i * (x i - xbar x)) / Sxx x := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by simp only [cSlope]; ring
  rw [h, ← Sxx_eq_sum_mul_sub x hn, div_self hS]

end Mat314
