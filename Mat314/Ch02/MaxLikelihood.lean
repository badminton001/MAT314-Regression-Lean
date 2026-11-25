/-
# 极大似然

对数似然的一阶条件回到正规方程，并给出 `σ̂² = S/n`。
-/
import Mat314.Ch02.Anova
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Mat314

open Finset

variable {n : ℕ}

/-- 正态误差下的对数似然。 -/
noncomputable def logLik (x y : Fin n → ℝ) (b0 b1 s2 : ℝ) : ℝ :=
  -((n : ℝ) / 2) * Real.log (2 * Real.pi) - ((n : ℝ) / 2) * Real.log s2
    + (-(1 / (2 * s2))) * S x y b0 b1

/-- `∂ℓ/∂β₀ = (1/σ²)∑ᵢ(yᵢ - β₀ - β₁xᵢ)`。 -/
lemma hasDerivAt_logLik_beta0 (x y : Fin n → ℝ) (b0 b1 s2 : ℝ) (hs2 : s2 ≠ 0) :
    HasDerivAt (fun t => logLik x y t b1 s2)
      ((1 / s2) * ∑ i, (y i - b0 - b1 * x i)) b0 := by
  have h := (hasDerivAt_S_beta0 x y b0 b1).const_mul (-(1 / (2 * s2)))
  have h2 := h.const_add
    (-((n : ℝ) / 2) * Real.log (2 * Real.pi) - ((n : ℝ) / 2) * Real.log s2)
  have hval : ∀ T : ℝ, (-(1 / (2 * s2))) * (-2 * T) = (1 / s2) * T := by
    intro T
    field_simp
  rw [hval] at h2
  exact h2

/-- `∂ℓ/∂β₁ = (1/σ²)∑ᵢxᵢ(yᵢ - β₀ - β₁xᵢ)`。 -/
lemma hasDerivAt_logLik_beta1 (x y : Fin n → ℝ) (b0 b1 s2 : ℝ) (hs2 : s2 ≠ 0) :
    HasDerivAt (fun t => logLik x y b0 t s2)
      ((1 / s2) * ∑ i, x i * (y i - b0 - b1 * x i)) b1 := by
  have h := (hasDerivAt_S_beta1 x y b0 b1).const_mul (-(1 / (2 * s2)))
  have h2 := h.const_add
    (-((n : ℝ) / 2) * Real.log (2 * Real.pi) - ((n : ℝ) / 2) * Real.log s2)
  have hval : ∀ T : ℝ, (-(1 / (2 * s2))) * (-2 * T) = (1 / s2) * T := by
    intro T
    field_simp
  rw [hval] at h2
  exact h2

/-- `∂ℓ/∂σ² = (S - nσ²)/(2σ⁴)`。 -/
lemma hasDerivAt_logLik_sigma2 (x y : Fin n → ℝ) (b0 b1 s2 : ℝ) (hs2 : 0 < s2) :
    HasDerivAt (fun t => logLik x y b0 b1 t)
      ((S x y b0 b1 - (n : ℝ) * s2) / (2 * s2 ^ 2)) s2 := by
  have hne : s2 ≠ 0 := ne_of_gt hs2
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(s2 ^ 2)⁻¹) s2 := hasDerivAt_inv hne
  have hlog : HasDerivAt (fun t : ℝ => Real.log t) s2⁻¹ s2 := Real.hasDerivAt_log hne
  have hmain : HasDerivAt
      (fun t : ℝ => -((n : ℝ) / 2) * Real.log t + (-(S x y b0 b1 / 2)) * t⁻¹)
      (-((n : ℝ) / 2) * s2⁻¹ + (-(S x y b0 b1 / 2)) * (-(s2 ^ 2)⁻¹)) s2 :=
    (HasDerivAt.const_mul (-((n : ℝ) / 2)) hlog).add
      (HasDerivAt.const_mul (-(S x y b0 b1 / 2)) hinv)
  have hbig := hmain.const_add (-((n : ℝ) / 2) * Real.log (2 * Real.pi))
  have hfun : (fun t => logLik x y b0 b1 t)
      = fun t => -((n : ℝ) / 2) * Real.log (2 * Real.pi)
          + (-((n : ℝ) / 2) * Real.log t + (-(S x y b0 b1 / 2)) * t⁻¹) := by
    funext t
    simp only [logLik]
    ring
  have hval : (-((n : ℝ) / 2) * s2⁻¹ + (-(S x y b0 b1 / 2)) * (-(s2 ^ 2)⁻¹))
      = (S x y b0 b1 - (n : ℝ) * s2) / (2 * s2 ^ 2) := by
    field_simp
    try ring
  rw [hval] at hbig
  rw [hfun]
  exact hbig

/-- 在最小二乘估计处，`ℓ` 对 `β₀`、`β₁` 的偏导同时为零：极大似然与最小二乘同解。 -/
theorem logLik_crit_at_ls (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0)
    (hs2 : s2 ≠ 0) :
    ((1 / s2) * ∑ i, resid x y i = 0 ∧ (1 / s2) * ∑ i, x i * resid x y i = 0) := by
  constructor
  · rw [sum_resid_eq_zero x y hn, mul_zero]
  · rw [sum_x_resid_eq_zero x y hn hS, mul_zero]

/-- `∂ℓ/∂σ² = 0` 等价于 `σ² = S/n`。 -/
theorem logLik_crit_sigma2 (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hs2 : 0 < s2) :
    (S x y b0 b1 - (n : ℝ) * s2) / (2 * s2 ^ 2) = 0 ↔ s2 = S x y b0 b1 / (n : ℝ) := by
  have h2 : (2 : ℝ) * s2 ^ 2 ≠ 0 := by positivity
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rw [eq_div_iff hn]; linarith
    · exact absurd h h2
  · intro h
    left
    rw [h]; field_simp; ring

end Mat314
