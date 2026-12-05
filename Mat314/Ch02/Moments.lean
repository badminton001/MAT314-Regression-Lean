import Mat314.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Independence.Basic

/-!
# 简单线性回归估计量的抽样性质

将 `β̂₀`、`β̂₁` 表示为观测值的线性组合，由此证明无偏性、方差、协方差及 Gauss–Markov 定理。
-/

namespace Mat314

open Finset MeasureTheory ProbabilityTheory

section Coefficients

variable {n : ℕ} {x : Fin n → ℝ}

/-- 截距估计量的线性组合系数：`dᵢ = 1 / n - x̄cᵢ`。 -/
noncomputable def cInt (x : Fin n → ℝ) (i : Fin n) : ℝ := 1 / (n : ℝ) - xbar x * cSlope x i

/-- 斜率系数平方和：`∑ᵢ cᵢ² = 1 / Sₓₓ`。 -/
lemma sum_cSlope_sq : ∑ i, cSlope x i ^ 2 = 1 / Sxx x := by
  have h : ∑ i, cSlope x i ^ 2 = (1 / Sxx x ^ 2) * ∑ i, (x i - xbar x) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [cSlope]; ring
  rw [h, ← Sxx]
  field_simp

/-- 截距系数之和为一：`∑ᵢ dᵢ = 1`。 -/
lemma sum_cInt_one (hn : (n : ℝ) ≠ 0) : ∑ i, cInt x i = 1 := by
  have h : ∑ i, cInt x i = (n : ℝ) * (1 / (n : ℝ)) - xbar x * ∑ i, cSlope x i := by
    simp only [cInt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_const_real]
  rw [h, sum_cSlope_zero x hn]
  field_simp
  ring

/-- 截距系数与自变量正交：`∑ᵢ dᵢxᵢ = 0`。 -/
lemma sum_cInt_mul_x (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) : ∑ i, cInt x i * x i = 0 := by
  have h : ∑ i, cInt x i * x i = (1 / (n : ℝ)) * ∑ i, x i - xbar x * ∑ i, cSlope x i * x i := by
    have hexp : ∑ i, cInt x i * x i = ∑ i, ((1 / (n : ℝ)) * x i - xbar x * (cSlope x i * x i)) :=
      Finset.sum_congr rfl fun i _ => by simp only [cInt]; ring
    rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [h, sum_cSlope_mul_x x hn hS, xbar]
  field_simp
  ring

/-- 截距系数平方和：`∑ᵢ dᵢ² = 1 / n + x̄² / Sₓₓ`。 -/
lemma sum_cInt_sq (hn : (n : ℝ) ≠ 0) :
    ∑ i, cInt x i ^ 2 = 1 / (n : ℝ) + xbar x ^ 2 / Sxx x := by
  have h : ∑ i, cInt x i ^ 2
      = (n : ℝ) * (1 / (n : ℝ)) ^ 2 - 2 * (1 / (n : ℝ)) * xbar x * ∑ i, cSlope x i
        + xbar x ^ 2 * ∑ i, cSlope x i ^ 2 := by
    have hexp : ∑ i, cInt x i ^ 2
        = ∑ i, ((1 / (n : ℝ)) ^ 2 - 2 * (1 / (n : ℝ)) * xbar x * cSlope x i
          + xbar x ^ 2 * cSlope x i ^ 2) :=
      Finset.sum_congr rfl fun i _ => by simp only [cInt]; ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_const_real]
  rw [h, sum_cSlope_zero x hn, sum_cSlope_sq]
  field_simp
  ring

/-- 截距系数与斜率系数内积：`∑ᵢ dᵢcᵢ = -x̄ / Sₓₓ`。 -/
lemma sum_cInt_mul_cSlope (hn : (n : ℝ) ≠ 0) :
    ∑ i, cInt x i * cSlope x i = -(xbar x / Sxx x) := by
  have h : ∑ i, cInt x i * cSlope x i
      = (1 / (n : ℝ)) * ∑ i, cSlope x i - xbar x * ∑ i, cSlope x i ^ 2 := by
    have hexp : ∑ i, cInt x i * cSlope x i
        = ∑ i, ((1 / (n : ℝ)) * cSlope x i - xbar x * cSlope x i ^ 2) :=
      Finset.sum_congr rfl fun i _ => by simp only [cInt]; ring
    rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [h, sum_cSlope_zero x hn, sum_cSlope_sq]
  ring

/-- `β̂₀` 表示为观测值的线性组合：`β̂₀ = ∑ᵢ dᵢyᵢ`。 -/
lemma beta0Hat_eq_sum_cInt (z : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    beta0Hat x z = ∑ i, cInt x i * z i := by
  have hy : ybar z = ∑ i, (1 / (n : ℝ)) * z i := by
    rw [ybar, xbar, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [beta0Hat, beta1Hat_eq_sum x z hn, hy, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [cInt]; ring

end Coefficients

/-! ### 线性组合的矩 -/

section LinearCombinations

variable {n : ℕ} {Ω : Type*}

/-- 观测值的线性组合 `∑ᵢ cᵢzᵢ`，视为随机变量。 -/
noncomputable def linComb (c : Fin n → ℝ) (z : Fin n → Ω → ℝ) (ω : Ω) : ℝ := ∑ i, c i * z i ω

/-- 斜率估计量的随机变量形式：`β̂₁ = ∑ᵢ cᵢyᵢ`。 -/
noncomputable def beta1RV (x : Fin n → ℝ) (y : Fin n → Ω → ℝ) : Ω → ℝ := linComb (cSlope x) y

/-- 截距估计量的随机变量形式：`β̂₀ = ∑ᵢ dᵢyᵢ`。 -/
noncomputable def beta0RV (x : Fin n → ℝ) (y : Fin n → Ω → ℝ) : Ω → ℝ := linComb (cInt x) y

/-- 样本均值的随机变量形式：`ȳ`。 -/
noncomputable def ybarRV (y : Fin n → Ω → ℝ) : Ω → ℝ := linComb (fun _ => 1 / (n : ℝ)) y

/-- `linComb` 逐点展开为函数和。 -/
lemma linComb_eq_sum (c : Fin n → ℝ) (z : Fin n → Ω → ℝ) :
    linComb c z = ∑ i, (fun ω => c i * z i ω) := by
  funext ω
  simp only [linComb, Finset.sum_apply]

end LinearCombinations

section MomentsEngine

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- 有限二阶矩随机变量的线性组合仍具二阶矩。 -/
lemma memLp_linComb (c : Fin n → ℝ) (z : Fin n → Ω → ℝ) (hz : ∀ i, MemLp (z i) 2 μ) :
    MemLp (linComb c z) 2 μ :=
  memLp_finsetSum Finset.univ fun i _ => (hz i).const_mul (c i)

/-- 期望的线性性：`E[∑ᵢ cᵢzᵢ] = ∑ᵢ cᵢE[zᵢ]`。 -/
lemma integral_sum_coef (c : Fin n → ℝ) (z : Fin n → Ω → ℝ) (hz : ∀ i, Integrable (z i) μ) :
    ∫ ω, linComb c z ω ∂μ = ∑ i, c i * ∫ ω, z i ω ∂μ := by
  change ∫ ω, ∑ i, c i * z i ω ∂μ = _
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_const_mul (c i) (z i)
  · intro i _; exact (hz i).const_mul (c i)

variable [IsProbabilityMeasure μ]

/-- 独立观测下 `Cov[zᵢ, ∑ⱼ cⱼzⱼ] = cᵢVar[zᵢ]`。 -/
lemma covariance_single_sum (c : Fin n → ℝ) (z : Fin n → Ω → ℝ) (hz : ∀ i, MemLp (z i) 2 μ)
    (hindep : Pairwise fun i j => IndepFun (z i) (z j) μ) (i : Fin n) :
    covariance (z i) (linComb c z) μ = c i * variance (z i) μ := by
  rw [linComb_eq_sum, covariance_sum_right (fun j => (hz j).const_mul (c j)) (hz i)]
  calc ∑ j, covariance (z i) (fun ω => c j * z j ω) μ
      = covariance (z i) (fun ω => c i * z i ω) μ := by
        refine Finset.sum_eq_single i ?_ (fun hi => absurd (Finset.mem_univ i) hi)
        intro j _ hji
        rw [covariance_const_mul_right,
          IndepFun.covariance_eq_zero (hindep (Ne.symm hji)) (hz i) (hz j), mul_zero]
    _ = c i * variance (z i) μ := by
        rw [covariance_const_mul_right, covariance_self (hz i).aemeasurable, mul_comm]

/-- 独立观测下两个线性组合的协方差：`Cov[∑ᵢ cᵢzᵢ, ∑ᵢ dᵢzᵢ] = ∑ᵢ cᵢdᵢVar[zᵢ]`。 -/
theorem covariance_linComb (c d : Fin n → ℝ) (z : Fin n → Ω → ℝ) (hz : ∀ i, MemLp (z i) 2 μ)
    (hindep : Pairwise fun i j => IndepFun (z i) (z j) μ) :
    covariance (linComb c z) (linComb d z) μ = ∑ i, c i * d i * variance (z i) μ := by
  rw [linComb_eq_sum, covariance_sum_left (fun i => (hz i).const_mul (c i))
    (memLp_linComb d z hz)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariance_const_mul_left, covariance_single_sum d z hz hindep i]
  ring

/-- 独立观测下线性组合的方差：`Var[∑ᵢ cᵢzᵢ] = ∑ᵢ cᵢ²Var[zᵢ]`。 -/
lemma variance_sum_coef (c : Fin n → ℝ) (z : Fin n → Ω → ℝ) (hz : ∀ i, MemLp (z i) 2 μ)
    (hindep : Pairwise fun i j => IndepFun (z i) (z j) μ) :
    variance (linComb c z) μ = ∑ i, c i ^ 2 * variance (z i) μ := by
  rw [← covariance_self (memLp_linComb c z hz).aemeasurable,
    covariance_linComb c c z hz hindep]
  exact Finset.sum_congr rfl fun i _ => by ring

end MomentsEngine

/-! ### 简单线性回归模型与估计量的矩 -/

section SLRMoments

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {x : Fin n → ℝ} {y : Fin n → Ω → ℝ} {β0 β1 σ2 : ℝ}

/-- 简单线性回归的随机模型：二阶矩有限、均值在直线上、同方差 `σ²`、观测两两独立。 -/
structure SLRModel (μ : Measure Ω) (x : Fin n → ℝ) (y : Fin n → Ω → ℝ)
    (β0 β1 σ2 : ℝ) : Prop where
  memLp : ∀ i, MemLp (y i) 2 μ
  mean : ∀ i, ∫ ω, y i ω ∂μ = β0 + β1 * x i
  varm : ∀ i, variance (y i) μ = σ2
  indep : Pairwise fun i j => IndepFun (y i) (y j) μ

/-- `E[β̂₁] = β₁`。 -/
theorem E_beta1Hat (M : SLRModel μ x y β0 β1 σ2) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    ∫ ω, beta1RV x y ω ∂μ = β1 := by
  rw [beta1RV, integral_sum_coef (cSlope x) y (fun i => (M.memLp i).integrable (by norm_num))]
  have h : ∑ i, cSlope x i * ∫ ω, y i ω ∂μ
      = β0 * ∑ i, cSlope x i + β1 * ∑ i, cSlope x i * x i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [M.mean i]; ring
  rw [h, sum_cSlope_zero x hn, sum_cSlope_mul_x x hn hS]
  ring

/-- `Var[β̂₁] = σ² / Sₓₓ`。 -/
theorem Var_beta1Hat (M : SLRModel μ x y β0 β1 σ2) :
    variance (beta1RV x y) μ = σ2 / Sxx x := by
  rw [beta1RV, variance_sum_coef (cSlope x) y M.memLp M.indep]
  have h : ∑ i, cSlope x i ^ 2 * variance (y i) μ = σ2 * ∑ i, cSlope x i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [M.varm i]; ring
  rw [h, sum_cSlope_sq]
  ring

/-- `E[β̂₀] = β₀`。 -/
theorem E_beta0Hat (M : SLRModel μ x y β0 β1 σ2) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    ∫ ω, beta0RV x y ω ∂μ = β0 := by
  rw [beta0RV, integral_sum_coef (cInt x) y (fun i => (M.memLp i).integrable (by norm_num))]
  have h : ∑ i, cInt x i * ∫ ω, y i ω ∂μ
      = β0 * ∑ i, cInt x i + β1 * ∑ i, cInt x i * x i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [M.mean i]; ring
  rw [h, sum_cInt_one hn, sum_cInt_mul_x hn hS]
  ring

/-- `Var[β̂₀] = σ²(1 / n + x̄² / Sₓₓ)`。 -/
theorem Var_beta0Hat (M : SLRModel μ x y β0 β1 σ2) (hn : (n : ℝ) ≠ 0) :
    variance (beta0RV x y) μ = σ2 * (1 / (n : ℝ) + xbar x ^ 2 / Sxx x) := by
  rw [beta0RV, variance_sum_coef (cInt x) y M.memLp M.indep]
  have h : ∑ i, cInt x i ^ 2 * variance (y i) μ = σ2 * ∑ i, cInt x i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [M.varm i]; ring
  rw [h, sum_cInt_sq hn]

/-- `Cov[ȳ, β̂₁] = 0`。 -/
theorem cov_ybar_beta1Hat (M : SLRModel μ x y β0 β1 σ2) (hn : (n : ℝ) ≠ 0) :
    covariance (ybarRV y) (beta1RV x y) μ = 0 := by
  rw [ybarRV, beta1RV, covariance_linComb _ _ y M.memLp M.indep]
  have h : ∑ i, (1 / (n : ℝ)) * cSlope x i * variance (y i) μ
      = (1 / (n : ℝ)) * σ2 * ∑ i, cSlope x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [M.varm i]; ring
  rw [h, sum_cSlope_zero x hn, mul_zero]

/-- `Cov[β̂₀, β̂₁] = -σ²x̄ / Sₓₓ`。 -/
theorem cov_beta0Hat_beta1Hat (M : SLRModel μ x y β0 β1 σ2) (hn : (n : ℝ) ≠ 0) :
    covariance (beta0RV x y) (beta1RV x y) μ = -(σ2 * xbar x / Sxx x) := by
  rw [beta0RV, beta1RV, covariance_linComb _ _ y M.memLp M.indep]
  have h : ∑ i, cInt x i * cSlope x i * variance (y i) μ
      = σ2 * ∑ i, cInt x i * cSlope x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [M.varm i]; ring
  rw [h, sum_cInt_mul_cSlope hn]
  ring

/-! ### Gauss–Markov 定理 -/

/-- Gauss–Markov 定理：在一切线性无偏估计量中，`β̂₁` 的方差最小。 -/
theorem gauss_markov (M : SLRModel μ x y β0 β1 σ2) (hS : 0 < Sxx x) (hσ : 0 < σ2)
    (c : Fin n → ℝ) (h1 : ∑ i, c i = 0) (h2 : ∑ i, c i * x i = 1) :
    σ2 / Sxx x ≤ variance (linComb c y) μ := by
  have hvar : variance (linComb c y) μ = σ2 * ∑ i, c i ^ 2 := by
    rw [variance_sum_coef c y M.memLp M.indep, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [M.varm i]; ring
  have hshift : ∑ i, c i * (x i - xbar x) = 1 := by
    have hexp : ∑ i, c i * (x i - xbar x) = ∑ i, c i * x i - xbar x * ∑ i, c i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, h2, h1]
    ring
  have hcs : (1 : ℝ) ≤ (∑ i, c i ^ 2) * Sxx x := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) c (fun i => x i - xbar x)
    rw [hshift, one_pow] at h
    exact h
  have hle : 1 / Sxx x ≤ ∑ i, c i ^ 2 := (div_le_iff₀ hS).mpr hcs
  rw [hvar]
  calc σ2 / Sxx x = σ2 * (1 / Sxx x) := by ring
    _ ≤ σ2 * ∑ i, c i ^ 2 := mul_le_mul_of_nonneg_left hle (le_of_lt hσ)

end SLRMoments

end Mat314
