import Mat314.Ch02.LeastSquares
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# 极大似然估计

正态误差假设下对数似然函数的一阶偏导与驻点条件：回归参数回到正规方程，方差估计给出 `σ̂² = S / n`。
-/

namespace Mat314

variable {n : ℕ}

/-- 正态误差下的对数似然函数 `ℓ(β₀, β₁, σ²)`。 -/
noncomputable def logLik (x y : Fin n → ℝ) (b0 b1 s2 : ℝ) : ℝ :=
  -((n : ℝ) / 2) * Real.log (2 * Real.pi) - ((n : ℝ) / 2) * Real.log s2
    + (-(1 / (2 * s2))) * S x y b0 b1

/-- `∂ℓ/∂β₀ = (1 / σ²)∑ᵢ (yᵢ - β₀ - β₁xᵢ)`。 -/
theorem hasDerivAt_logLik_beta0 (x y : Fin n → ℝ) (b0 b1 s2 : ℝ) (hs2 : s2 ≠ 0) :
    HasDerivAt (fun t => logLik x y t b1 s2)
      ((1 / s2) * ∑ i, (y i - b0 - b1 * x i)) b0 := by
  have h := ((hasDerivAt_S_beta0 x y b0 b1).const_mul (-(1 / (2 * s2)))).const_add
    (-((n : ℝ) / 2) * Real.log (2 * Real.pi) - ((n : ℝ) / 2) * Real.log s2)
  have hval : -(1 / (2 * s2)) * (-2 * ∑ i, (y i - b0 - b1 * x i))
      = (1 / s2) * ∑ i, (y i - b0 - b1 * x i) := by
    generalize ∑ i, (y i - b0 - b1 * x i) = T
    field_simp
  rwa [hval] at h

/-- `∂ℓ/∂β₁ = (1 / σ²)∑ᵢ xᵢ(yᵢ - β₀ - β₁xᵢ)`。 -/
theorem hasDerivAt_logLik_beta1 (x y : Fin n → ℝ) (b0 b1 s2 : ℝ) (hs2 : s2 ≠ 0) :
    HasDerivAt (fun t => logLik x y b0 t s2)
      ((1 / s2) * ∑ i, x i * (y i - b0 - b1 * x i)) b1 := by
  have h := ((hasDerivAt_S_beta1 x y b0 b1).const_mul (-(1 / (2 * s2)))).const_add
    (-((n : ℝ) / 2) * Real.log (2 * Real.pi) - ((n : ℝ) / 2) * Real.log s2)
  have hval : -(1 / (2 * s2)) * (-2 * ∑ i, x i * (y i - b0 - b1 * x i))
      = (1 / s2) * ∑ i, x i * (y i - b0 - b1 * x i) := by
    generalize ∑ i, x i * (y i - b0 - b1 * x i) = T
    field_simp
  rwa [hval] at h

/-- `∂ℓ/∂σ² = (S - nσ²) / (2σ⁴)`。 -/
theorem hasDerivAt_logLik_sigma2 (x y : Fin n → ℝ) (b0 b1 s2 : ℝ) (hs2 : 0 < s2) :
    HasDerivAt (fun t => logLik x y b0 b1 t)
      ((S x y b0 b1 - (n : ℝ) * s2) / (2 * s2 ^ 2)) s2 := by
  have hne : s2 ≠ 0 := ne_of_gt hs2
  have hmain : HasDerivAt
      (fun t : ℝ => -((n : ℝ) / 2) * Real.log t + (-(S x y b0 b1 / 2)) * t⁻¹)
      (-((n : ℝ) / 2) * s2⁻¹ + (-(S x y b0 b1 / 2)) * (-(s2 ^ 2)⁻¹)) s2 :=
    ((Real.hasDerivAt_log hne).const_mul (-((n : ℝ) / 2))).add
      ((hasDerivAt_inv hne).const_mul (-(S x y b0 b1 / 2)))
  have hbig := hmain.const_add (-((n : ℝ) / 2) * Real.log (2 * Real.pi))
  convert hbig using 1
  · funext t; simp only [logLik]; ring
  · field_simp; ring

/-- 在最小二乘估计处，`ℓ` 对 `β₀`、`β₁` 的偏导同时为零。 -/
theorem logLik_crit_at_ls (x y : Fin n → ℝ) (s2 : ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    (1 / s2) * ∑ i, resid x y i = 0 ∧ (1 / s2) * ∑ i, x i * resid x y i = 0 := by
  exact ⟨by rw [sum_resid_eq_zero x y hn, mul_zero],
    by rw [sum_x_resid_eq_zero x y hn hS, mul_zero]⟩

/-- `∂ℓ/∂σ² = 0 ↔ σ² = S / n`。 -/
theorem logLik_crit_sigma2 (x y : Fin n → ℝ) (b0 b1 s2 : ℝ)
    (hn : (n : ℝ) ≠ 0) (hs2 : 0 < s2) :
    (S x y b0 b1 - (n : ℝ) * s2) / (2 * s2 ^ 2) = 0 ↔ s2 = S x y b0 b1 / (n : ℝ) := by
  have h2 : (2 : ℝ) * s2 ^ 2 ≠ 0 := by positivity
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rw [eq_div_iff hn]; linarith
    · exact absurd h h2
  · intro h
    left
    rw [h]
    field_simp
    ring

end Mat314
