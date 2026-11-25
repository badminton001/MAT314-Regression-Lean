/-
# 残差的性质

`∑eᵢ = 0` 与 `∑xᵢeᵢ = 0` 即正规方程；这里补上其余三条正交性。
-/
import Mat314.Ch02.LeastSquares

namespace Mat314

open Finset

variable {n : ℕ}

/-- 性质 2：`∑ᵢ ŷᵢ = ∑ᵢ yᵢ`（拟合值与观测值同和）。 -/
lemma sum_y_eq_sum_fitted (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    ∑ i, y i = ∑ i, fitted x y i := by
  have h : ∑ i, fitted x y i = ∑ i, y i - ∑ i, resid x y i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [resid]; ring
  rw [h, sum_resid_eq_zero x y hn, sub_zero]

/-- 性质 3：`ȳ = β̂₀ + β̂₁ x̄`，即回归线必过样本均值点 `(x̄, ȳ)`。 -/
lemma beta0Hat_add_beta1Hat_mul_xbar (x y : Fin n → ℝ) :
    beta0Hat x y + beta1Hat x y * xbar x = ybar y := by
  simp only [beta0Hat]; ring

/-- 性质 5：`∑ᵢ ŷᵢ eᵢ = 0`（拟合值与残差正交）。 -/
lemma sum_fitted_mul_resid (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    ∑ i, fitted x y i * resid x y i = 0 := by
  have hpt : ∀ i : Fin n, fitted x y i * resid x y i
      = beta0Hat x y * resid x y i + beta1Hat x y * (x i * resid x y i) := by
    intro i; simp only [fitted]; ring
  rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_resid_eq_zero x y hn, sum_x_resid_eq_zero x y hn hS]
  ring

end Mat314
