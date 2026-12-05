import Mat314.Ch02.Moments
import Mat314.Ch02.Residuals

/-!
# 误差方差估计的无偏性

证明简单线性回归中 `E[SS_Res] = (n - 2)σ²`，由此得到 `MS_Res = SS_Res / (n - 2)` 无偏，
而极大似然估计 `σ̂² = SS_Res / n` 有偏。
-/

namespace Mat314

open Finset MeasureTheory ProbabilityTheory

section Definitions

variable {n : ℕ} {Ω : Type*}

/-- 拟合值 `ŷᵢ = ∑ⱼ bᵢⱼyⱼ` 的系数：`bᵢⱼ = dⱼ + cⱼxᵢ`。 -/
noncomputable def cFit (x : Fin n → ℝ) (i j : Fin n) : ℝ := cInt x j + cSlope x j * x i

/-- 拟合值 `ŷᵢ` 的随机变量形式。 -/
noncomputable def yhatRV (x : Fin n → ℝ) (y : Fin n → Ω → ℝ) (i : Fin n) : Ω → ℝ :=
  linComb (cFit x i) y

/-- 残差 `eᵢ = yᵢ - ŷᵢ` 的随机变量形式。 -/
noncomputable def residRV (x : Fin n → ℝ) (y : Fin n → Ω → ℝ) (i : Fin n) : Ω → ℝ :=
  fun ω => y i ω - yhatRV x y i ω

/-- 残差平方和的随机变量形式。 -/
noncomputable def SSResRV (x : Fin n → ℝ) (y : Fin n → Ω → ℝ) : Ω → ℝ :=
  fun ω => SSRes x (fun j => y j ω)

/-- 拟合值的随机变量形式逐点等于样本拟合值：`ŷᵢ = β̂₀ + β̂₁xᵢ`。 -/
lemma yhatRV_eq (x : Fin n → ℝ) (y : Fin n → Ω → ℝ) (hn : (n : ℝ) ≠ 0) (i : Fin n) (ω : Ω) :
    yhatRV x y i ω = beta0Hat x (fun j => y j ω) + beta1Hat x (fun j => y j ω) * x i := by
  simp only [yhatRV, linComb, cFit]
  rw [beta0Hat_eq_sum_cInt (fun j => y j ω) hn, beta1Hat_eq_sum x (fun j => y j ω) hn,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `∑ⱼ bᵢⱼ(β₀ + β₁xⱼ) = β₀ + β₁xᵢ`。 -/
lemma sum_cFit_mul_mean (x : Fin n → ℝ) (β0 β1 : ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0)
    (i : Fin n) : ∑ j, cFit x i j * (β0 + β1 * x j) = β0 + β1 * x i := by
  have h : ∑ j, cFit x i j * (β0 + β1 * x j)
      = ∑ j, (β0 * cInt x j + β1 * (cInt x j * x j) + (x i * β0) * cSlope x j
        + (x i * β1) * (cSlope x j * x j)) :=
    Finset.sum_congr rfl fun j _ => by simp only [cFit]; ring
  rw [h]
  simp only [Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_cInt_one hn, sum_cInt_mul_x hn hS, sum_cSlope_zero x hn, sum_cSlope_mul_x x hn hS]
  ring

/-- `SS_Res = ∑ᵢ eᵢyᵢ`。 -/
lemma SSRes_eq_sum_resid_mul (x z : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    SSRes x z = ∑ i, resid x z i * z i := by
  have hsym : ∑ i, resid x z i * fitted x z i = 0 := by
    rw [← sum_fitted_mul_resid x z hn hS]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 : ∑ i, resid x z i ^ 2 = ∑ i, (resid x z i * z i - resid x z i * fitted x z i) :=
    Finset.sum_congr rfl fun i _ => by simp only [resid]; ring
  rw [SSRes, h1, Finset.sum_sub_distrib, hsym, sub_zero]

end Definitions

section Expectations

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {x : Fin n → ℝ} {y : Fin n → Ω → ℝ} {β0 β1 σ2 : ℝ}

/-- 拟合值具有有限二阶矩。 -/
lemma memLp_yhatRV (M : SLRModel μ x y β0 β1 σ2) (i : Fin n) : MemLp (yhatRV x y i) 2 μ :=
  memLp_linComb (cFit x i) y M.memLp

/-- 残差具有有限二阶矩。 -/
lemma memLp_residRV (M : SLRModel μ x y β0 β1 σ2) (i : Fin n) : MemLp (residRV x y i) 2 μ :=
  (M.memLp i).sub (memLp_yhatRV M i)

variable [IsProbabilityMeasure μ]

/-- `E[ŷᵢ] = β₀ + β₁xᵢ`。 -/
lemma integral_yhatRV (M : SLRModel μ x y β0 β1 σ2) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0)
    (i : Fin n) : ∫ ω, yhatRV x y i ω ∂μ = β0 + β1 * x i := by
  rw [yhatRV, integral_sum_coef (cFit x i) y (fun j => (M.memLp j).integrable (by norm_num))]
  calc ∑ j, cFit x i j * ∫ ω, y j ω ∂μ = ∑ j, cFit x i j * (β0 + β1 * x j) :=
        Finset.sum_congr rfl fun j _ => by rw [M.mean j]
    _ = β0 + β1 * x i := sum_cFit_mul_mean x β0 β1 hn hS i

/-- `E[eᵢ] = 0`。 -/
lemma integral_residRV (M : SLRModel μ x y β0 β1 σ2) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0)
    (i : Fin n) : ∫ ω, residRV x y i ω ∂μ = 0 := by
  unfold residRV
  rw [integral_sub ((M.memLp i).integrable (by norm_num))
    ((memLp_yhatRV M i).integrable (by norm_num)), M.mean i, integral_yhatRV M hn hS i, sub_self]

/-- `Cov[eᵢ, yᵢ] = σ²(1 - bᵢᵢ)`。 -/
lemma covariance_resid_y (M : SLRModel μ x y β0 β1 σ2) (i : Fin n) :
    covariance (residRV x y i) (y i) μ = σ2 * (1 - cFit x i i) := by
  have hsplit : residRV x y i = fun ω => y i ω - yhatRV x y i ω := rfl
  rw [hsplit, covariance_fun_sub_left (M.memLp i) (memLp_yhatRV M i) (M.memLp i), yhatRV,
    covariance_self (M.memLp i).aemeasurable, M.varm i, covariance_comm,
    covariance_single_sum (cFit x i) y M.memLp M.indep i, M.varm i]
  ring

/-- `E[SS_Res] = (n - 2)σ²`。 -/
theorem E_SSRes (M : SLRModel μ x y β0 β1 σ2) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    ∫ ω, SSResRV x y ω ∂μ = ((n : ℝ) - 2) * σ2 := by
  have hpt : ∀ ω, SSResRV x y ω = ∑ i, residRV x y i ω * y i ω := by
    intro ω
    rw [SSResRV, SSRes_eq_sum_resid_mul x (fun j => y j ω) hn hS]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [resid, fitted, residRV, yhatRV_eq x y hn i ω]
  have hprod : ∀ i : Fin n, ∫ ω, residRV x y i ω * y i ω ∂μ = σ2 * (1 - cFit x i i) := by
    intro i
    have hcov := covariance_eq_sub (hX := memLp_residRV M i) (hY := M.memLp i)
    rw [integral_residRV M hn hS i, zero_mul, sub_zero] at hcov
    simp only [Pi.mul_apply] at hcov
    rw [← hcov, covariance_resid_y M i]
  have hsum : ∑ i, cFit x i i = 2 := by
    have h1 : ∑ i, cFit x i i = ∑ i, cInt x i + ∑ i, cSlope x i * x i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => rfl
    rw [h1, sum_cInt_one hn, sum_cSlope_mul_x x hn hS]
    norm_num
  simp_rw [hpt]
  rw [integral_finsetSum]
  · calc ∑ i, ∫ ω, residRV x y i ω * y i ω ∂μ = ∑ i, σ2 * (1 - cFit x i i) :=
          Finset.sum_congr rfl fun i _ => hprod i
      _ = ((n : ℝ) - 2) * σ2 := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_const_real, hsum]
          ring
  · intro i _
    exact (memLp_residRV M i).integrable_mul (M.memLp i)

/-- `MS_Res = SS_Res / (n - 2)` 无偏：`E[MS_Res] = σ²`。 -/
theorem E_MSRes (M : SLRModel μ x y β0 β1 σ2) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0)
    (hn2 : (n : ℝ) - 2 ≠ 0) : ∫ ω, SSResRV x y ω / ((n : ℝ) - 2) ∂μ = σ2 := by
  rw [integral_div, E_SSRes M hn hS]
  field_simp

/-- 极大似然估计 `σ̂² = SS_Res / n` 有偏：`E[σ̂²] = ((n - 2) / n)σ²`。 -/
theorem E_mle_sigma2 (M : SLRModel μ x y β0 β1 σ2) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    ∫ ω, SSResRV x y ω / (n : ℝ) ∂μ = ((n : ℝ) - 2) / (n : ℝ) * σ2 := by
  rw [integral_div, E_SSRes M hn hS]
  ring

end Expectations

end Mat314
