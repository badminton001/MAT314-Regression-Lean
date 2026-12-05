import Mat314.Ch02.LeastSquares

/-!
# 残差与拟合值的正交性质

由正规方程推出的基本恒等式：拟合值与观测值同和、回归线过样本均值点、拟合值与残差正交。
-/

namespace Mat314

open Finset

variable {n : ℕ}

/-- 拟合值与观测值之和相等：`∑ᵢ yᵢ = ∑ᵢ ŷᵢ`。 -/
theorem sum_y_eq_sum_fitted (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    ∑ i, y i = ∑ i, fitted x y i := by
  have h : ∑ i, fitted x y i = ∑ i, y i - ∑ i, resid x y i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [resid]; ring
  rw [h, sum_resid_eq_zero x y hn, sub_zero]

/-- 回归线过样本均值点：`β̂₀ + β̂₁x̄ = ȳ`。 -/
theorem beta0Hat_add_beta1Hat_mul_xbar (x y : Fin n → ℝ) :
    beta0Hat x y + beta1Hat x y * xbar x = ybar y := by
  simp only [beta0Hat]
  ring

/-- 拟合值与残差正交：`∑ᵢ ŷᵢeᵢ = 0`。 -/
theorem sum_fitted_mul_resid (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    ∑ i, fitted x y i * resid x y i = 0 := by
  have h : ∑ i, fitted x y i * resid x y i
      = ∑ i, (beta0Hat x y * resid x y i + beta1Hat x y * (x i * resid x y i)) :=
    Finset.sum_congr rfl fun i _ => by simp only [fitted]; ring
  rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_resid_eq_zero x y hn, sum_x_resid_eq_zero x y hn hS]
  ring

end Mat314
