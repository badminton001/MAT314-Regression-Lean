/-
# 公共定义

样本均值、校正平方和、最小二乘估计量、拟合值、残差，以及跨章复用的求和恒等式。
-/
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Mat314

open Finset

variable {n : ℕ}

/-! ### 定义 -/

/-- 样本均值 `x̄`。 -/
noncomputable def xbar (x : Fin n → ℝ) : ℝ := (∑ i, x i) / (n : ℝ)

/-- 响应变量的样本均值 `ȳ`。 -/
noncomputable def ybar (y : Fin n → ℝ) : ℝ := (∑ i, y i) / (n : ℝ)

/-- 校正平方和 `Sₓₓ = ∑ᵢ (xᵢ - x̄)²`。 -/
noncomputable def Sxx (x : Fin n → ℝ) : ℝ := ∑ i, (x i - xbar x) ^ 2

/-- 校正交叉积 `Sₓᵧ = ∑ᵢ (xᵢ - x̄)(yᵢ - ȳ)`。 -/
noncomputable def Sxy (x y : Fin n → ℝ) : ℝ := ∑ i, (x i - xbar x) * (y i - ybar y)

/-- 校正平方和 `Sᵧᵧ = ∑ᵢ (yᵢ - ȳ)²`。 -/
noncomputable def Syy (y : Fin n → ℝ) : ℝ := ∑ i, (y i - ybar y) ^ 2

/-- 斜率的最小二乘估计 `β̂₁ = Sₓᵧ / Sₓₓ`。 -/
noncomputable def beta1Hat (x y : Fin n → ℝ) : ℝ := Sxy x y / Sxx x

/-- 截距的最小二乘估计 `β̂₀ = ȳ - β̂₁ x̄`。 -/
noncomputable def beta0Hat (x y : Fin n → ℝ) : ℝ := ybar y - beta1Hat x y * xbar x

/-- 拟合值 `ŷᵢ = β̂₀ + β̂₁ xᵢ`。 -/
noncomputable def fitted (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  beta0Hat x y + beta1Hat x y * x i

/-- 残差 `eᵢ = yᵢ - ŷᵢ`。 -/
noncomputable def resid (x y : Fin n → ℝ) (i : Fin n) : ℝ := y i - fitted x y i

/-- 残差平方和 `SS_Res = ∑ᵢ eᵢ²`。 -/
noncomputable def SSRes (x y : Fin n → ℝ) : ℝ := ∑ i, resid x y i ^ 2

/-- 总平方和 `SS_T = ∑ᵢ (yᵢ - ȳ)²`。 -/
noncomputable def SST (y : Fin n → ℝ) : ℝ := ∑ i, (y i - ybar y) ^ 2

/-- 回归平方和 `SS_R = ∑ᵢ (ŷᵢ - ȳ)²`。 -/
noncomputable def SSR (x y : Fin n → ℝ) : ℝ := ∑ i, (fitted x y i - ybar y) ^ 2

/-- 残差均方 `MS_Res = SS_Res / (n - 2)`。 -/
noncomputable def MSRes (x y : Fin n → ℝ) : ℝ := SSRes x y / ((n : ℝ) - 2)

/-- 判定系数 `R² = SS_R / SS_T`。 -/
noncomputable def R2 (x y : Fin n → ℝ) : ℝ := SSR x y / SST y

/-! ### 求和恒等式

这些是全部代数结论的地基：均值把它自己的离差和吃掉。
-/

/-- 常数的 `Fin n` 求和。 -/
lemma sum_const_real (c : ℝ) : ∑ _i : Fin n, c = (n : ℝ) * c := by
  simp [Finset.sum_const, nsmul_eq_mul]

lemma sum_sub_xbar (x : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) : ∑ i, (x i - xbar x) = 0 := by
  rw [Finset.sum_sub_distrib, sum_const_real, xbar]
  field_simp
  ring

lemma sum_sub_ybar (y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) : ∑ i, (y i - ybar y) = 0 := by
  rw [Finset.sum_sub_distrib, sum_const_real, ybar]
  field_simp
  ring

/-- `Sₓₓ` 也等于 `∑ᵢ xᵢ(xᵢ - x̄)`：展开后交叉项被 `sum_sub_xbar` 消掉。 -/
lemma Sxx_eq_sum_mul_sub (x : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    Sxx x = ∑ i, x i * (x i - xbar x) := by
  have hS : Sxx x = ∑ i, (x i - xbar x) ^ 2 := rfl
  have key : Sxx x + xbar x * ∑ i, (x i - xbar x) = ∑ i, x i * (x i - xbar x) := by
    rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← key, sum_sub_xbar x hn, mul_zero, add_zero]

/-- 计算式 `Sₓₓ = ∑xᵢ² - n x̄²`。 -/
lemma Sxx_eq (x : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    Sxx x = ∑ i, x i ^ 2 - (n : ℝ) * xbar x ^ 2 := by
  have hS : Sxx x = ∑ i, (x i - xbar x) ^ 2 := rfl
  have hterm : ∀ i : Fin n, (x i - xbar x) ^ 2
      = x i ^ 2 - 2 * xbar x * x i + xbar x ^ 2 := by
    intro i; ring
  have h1 : ∑ i, (x i ^ 2 - 2 * xbar x * x i + xbar x ^ 2)
      = ∑ i, x i ^ 2 - 2 * xbar x * ∑ i, x i + (n : ℝ) * xbar x ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_const_real]
  calc Sxx x = ∑ i, (x i ^ 2 - 2 * xbar x * x i + xbar x ^ 2) := by
        rw [hS]; exact Finset.sum_congr rfl fun i _ => hterm i
    _ = ∑ i, x i ^ 2 - 2 * xbar x * ∑ i, x i + (n : ℝ) * xbar x ^ 2 := h1
    _ = ∑ i, x i ^ 2 - (n : ℝ) * xbar x ^ 2 := by
        rw [xbar]; field_simp; ring

/-- `Sₓₓ` 的计算式：`∑xᵢ² - (∑xᵢ)²/n`。 -/
lemma Sxx_eq' (x : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    Sxx x = ∑ i, x i ^ 2 - (∑ i, x i) ^ 2 / (n : ℝ) := by
  rw [Sxx_eq x hn, xbar]; field_simp

/-- 计算式 `Sₓᵧ = ∑xᵢyᵢ - n x̄ ȳ`。 -/
lemma Sxy_eq (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    Sxy x y = ∑ i, x i * y i - (n : ℝ) * xbar x * ybar y := by
  have hS : Sxy x y = ∑ i, (x i - xbar x) * (y i - ybar y) := rfl
  have hterm : ∀ i : Fin n, (x i - xbar x) * (y i - ybar y)
      = x i * y i - xbar x * y i - ybar y * x i + xbar x * ybar y := by
    intro i; ring
  have h1 : ∑ i, (x i * y i - xbar x * y i - ybar y * x i + xbar x * ybar y)
      = ∑ i, x i * y i - xbar x * ∑ i, y i - ybar y * ∑ i, x i
          + (n : ℝ) * (xbar x * ybar y) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_const_real]
  calc Sxy x y
      = ∑ i, (x i * y i - xbar x * y i - ybar y * x i + xbar x * ybar y) := by
        rw [hS]; exact Finset.sum_congr rfl fun i _ => hterm i
    _ = ∑ i, x i * y i - xbar x * ∑ i, y i - ybar y * ∑ i, x i
          + (n : ℝ) * (xbar x * ybar y) := h1
    _ = ∑ i, x i * y i - (n : ℝ) * xbar x * ybar y := by
        rw [xbar, ybar]; field_simp; ring

/-- `Sₓᵧ` 的计算式：`∑xᵢyᵢ - (∑xᵢ)(∑yᵢ)/n`。 -/
lemma Sxy_eq' (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    Sxy x y = ∑ i, x i * y i - (∑ i, x i) * (∑ i, y i) / (n : ℝ) := by
  rw [Sxy_eq x y hn, xbar, ybar]; field_simp

/-- `∑ᵢ xᵢ(yᵢ - ȳ) = Sₓᵧ`：把 `xᵢ` 换成 `(xᵢ - x̄) + x̄`，第二项被 `sum_sub_ybar` 消掉。 -/
lemma sum_x_mul_sub_ybar (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    ∑ i, x i * (y i - ybar y) = Sxy x y := by
  have hSxy : Sxy x y = ∑ i, (x i - xbar x) * (y i - ybar y) := rfl
  have key : ∑ i, x i * (y i - ybar y)
      = ∑ i, (x i - xbar x) * (y i - ybar y) + xbar x * ∑ i, (y i - ybar y) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hSxy, key, sum_sub_ybar y hn, mul_zero, add_zero]

/-- 残差的展开式：把 `β̂₀` 代回去，`eᵢ = (yᵢ - ȳ) - β̂₁(xᵢ - x̄)`。 -/
lemma resid_eq (x y : Fin n → ℝ) (i : Fin n) :
    resid x y i = (y i - ybar y) - beta1Hat x y * (x i - xbar x) := by
  simp only [resid, fitted, beta0Hat]; ring

/-- `β̂₁` 的定义式乘法形式：`β̂₁ Sₓₓ = Sₓᵧ`。 -/
lemma beta1Hat_mul_Sxx (x y : Fin n → ℝ) (hS : Sxx x ≠ 0) :
    beta1Hat x y * Sxx x = Sxy x y := by
  rw [beta1Hat]; field_simp

/-- `β̂₁` 写成 `y` 的线性组合：`β̂₁ = ∑ᵢ cᵢ yᵢ`，`cᵢ = (xᵢ - x̄)/Sₓₓ`。 -/
lemma beta1Hat_eq_sum (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (_hS : Sxx x ≠ 0) :
    beta1Hat x y = ∑ i, ((x i - xbar x) / Sxx x) * y i := by
  have hzero : ∑ i, ((x i - xbar x) / Sxx x) * ybar y = 0 := by
    rw [← Finset.sum_mul, ← Finset.sum_div, sum_sub_xbar x hn]; simp
  have hsplit : ∑ i, ((x i - xbar x) / Sxx x) * (y i - ybar y)
      = ∑ i, ((x i - xbar x) / Sxx x) * y i := by
    have hterm : ∀ i : Fin n, ((x i - xbar x) / Sxx x) * (y i - ybar y)
        = ((x i - xbar x) / Sxx x) * y i - ((x i - xbar x) / Sxx x) * ybar y := by
      intro i; ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, hzero, sub_zero]
  have hsum : ∑ i, ((x i - xbar x) / Sxx x) * (y i - ybar y) = Sxy x y / Sxx x := by
    have hSxy : Sxy x y = ∑ i, (x i - xbar x) * (y i - ybar y) := rfl
    rw [hSxy, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [beta1Hat, ← hsum, ← hsplit]

/-- 线性组合系数的正交性：`∑ᵢ cᵢ = 0`，`cᵢ = (xᵢ - x̄)/Sₓₓ`。 -/
lemma sum_coef_eq_zero (x : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (_hS : Sxx x ≠ 0) :
    ∑ i, (x i - xbar x) / Sxx x = 0 := by
  rw [← Finset.sum_div, sum_sub_xbar x hn, zero_div]

/-- 线性组合系数的正交性：`∑ᵢ cᵢ xᵢ = 1`，`cᵢ = (xᵢ - x̄)/Sₓₓ`。 -/
lemma sum_coef_mul_eq_one (x : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    ∑ i, ((x i - xbar x) / Sxx x) * x i = 1 := by
  have h : ∑ i, ((x i - xbar x) / Sxx x) * x i = (∑ i, x i * (x i - xbar x)) / Sxx x := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, ← Sxx_eq_sum_mul_sub x hn, div_self hS]

end Mat314
