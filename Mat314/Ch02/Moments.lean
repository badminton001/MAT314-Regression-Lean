/-
# 抽样性质

`β̂₀`、`β̂₁` 是观测值的线性组合。先证线性组合的期望与方差，再代入系数向量，
得到无偏性、方差、协方差与 Gauss–Markov 定理。
-/
import Mat314.Ch02.Anova
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

namespace Mat314

open Finset MeasureTheory ProbabilityTheory

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {x : Fin n → ℝ}

/-- 简单线性回归的随机模型：二阶矩有限、均值在直线上、方差同为 `σ²`、观测相互独立。 -/
structure SLRModel (μ : Measure Ω) (x : Fin n → ℝ) (y : Fin n → Ω → ℝ)
    (β0 β1 σ2 : ℝ) : Prop where
  memLp : ∀ i, MemLp (y i) 2 μ
  mean : ∀ i, ∫ ω, y i ω ∂μ = β0 + β1 * x i
  varm : ∀ i, variance (y i) μ = σ2
  indep : Pairwise fun i j => IndepFun (y i) (y j) μ

/-- 系数为 `c` 的线性组合 `∑ᵢ cᵢyᵢ`，视为随机变量。 -/
noncomputable def linComb (c : Fin n → ℝ) (z : Fin n → Ω → ℝ) (ω : Ω) : ℝ := ∑ i, c i * z i ω

/-- 斜率估计量的系数：`cᵢ = (xᵢ - x̄)/Sₓₓ`。 -/
noncomputable def cSlope (x : Fin n → ℝ) (i : Fin n) : ℝ := (x i - xbar x) / Sxx x

/-- 截距估计量的系数：`dᵢ = 1/n - x̄cᵢ`。 -/
noncomputable def cInt (x : Fin n → ℝ) (i : Fin n) : ℝ := 1 / (n : ℝ) - xbar x * cSlope x i

/-- 斜率估计量 `β̂₁ = ∑ᵢ cᵢyᵢ`。 -/
noncomputable def beta1RV (x : Fin n → ℝ) (y : Fin n → Ω → ℝ) : Ω → ℝ := linComb (cSlope x) y

/-- 截距估计量 `β̂₀ = ∑ᵢ dᵢyᵢ`。 -/
noncomputable def beta0RV (x : Fin n → ℝ) (y : Fin n → Ω → ℝ) : Ω → ℝ := linComb (cInt x) y

/-- 样本均值 `ȳ`。 -/
noncomputable def ybarRV (y : Fin n → Ω → ℝ) : Ω → ℝ := linComb (fun _ => 1 / (n : ℝ)) y

lemma linComb_eq_sum (c : Fin n → ℝ) (z : Fin n → Ω → ℝ) :
    linComb c z = ∑ i, (fun ω => c i * z i ω) := by
  funext ω
  simp only [linComb, Finset.sum_apply]

lemma memLp_linComb (c : Fin n → ℝ) (z : Fin n → Ω → ℝ) (hz : ∀ i, MemLp (z i) 2 μ) :
    MemLp (linComb c z) 2 μ := by
  have h : MemLp (fun ω : Ω => ∑ i : Fin n, c i * z i ω) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ => (hz i).const_mul (c i)
  have hfun : linComb c z = fun ω => ∑ i, c i * z i ω := rfl
  rw [hfun]
  exact h

/-! ### 引擎 -/

/-- `E[∑ᵢ cᵢyᵢ] = ∑ᵢ cᵢE[yᵢ]`。 -/
lemma integral_sum_coef (c : Fin n → ℝ) (z : Fin n → Ω → ℝ) (hz : ∀ i, Integrable (z i) μ) :
    ∫ ω, linComb c z ω ∂μ = ∑ i, c i * ∫ ω, z i ω ∂μ := by
  have hfun : (fun ω => linComb c z ω) = fun ω => ∑ i, c i * z i ω := rfl
  rw [hfun, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_const_mul (c i) (z i)
  · intro i _; exact (hz i).const_mul (c i)

/-- 独立观测下，线性组合的方差只累加各项方差。 -/
lemma variance_sum_coef (c : Fin n → ℝ) (z : Fin n → Ω → ℝ) (hz : ∀ i, MemLp (z i) 2 μ)
    (hindep : Pairwise fun i j => IndepFun (z i) (z j) μ) :
    variance (linComb c z) μ = ∑ i, c i ^ 2 * variance (z i) μ := by
  have hfun : linComb c z = fun ω => ∑ i, c i * z i ω := rfl
  rw [hfun, variance_fun_sum (fun i => (hz i).const_mul (c i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdiag : covariance (fun ω => c i * z i ω) (fun ω => c i * z i ω) μ
      = c i ^ 2 * variance (z i) μ := by
    rw [covariance_self ((hz i).aemeasurable.const_mul (c i)), variance_const_mul]
  calc ∑ j, covariance (fun ω => c i * z i ω) (fun ω => c j * z j ω) μ
      = covariance (fun ω => c i * z i ω) (fun ω => c i * z i ω) μ := by
        refine Finset.sum_eq_single i ?_ ?_
        · intro j _ hji
          rw [covariance_const_mul_left, covariance_const_mul_right,
            IndepFun.covariance_eq_zero (hindep (Ne.symm hji)) (hz i) (hz j)]
          ring
        · intro hi; exact absurd (Finset.mem_univ i) hi
    _ = c i ^ 2 * variance (z i) μ := hdiag

/-- `Cov[yᵢ, ∑ⱼ cⱼyⱼ] = cᵢVar[yᵢ]`。 -/
lemma covariance_single_sum (c : Fin n → ℝ) (z : Fin n → Ω → ℝ) (hz : ∀ i, MemLp (z i) 2 μ)
    (hindep : Pairwise fun i j => IndepFun (z i) (z j) μ) (i : Fin n) :
    covariance (z i) (linComb c z) μ = c i * variance (z i) μ := by
  rw [linComb_eq_sum, covariance_sum_right (fun j => (hz j).const_mul (c j)) (hz i)]
  calc ∑ j, covariance (z i) (fun ω => c j * z j ω) μ
      = covariance (z i) (fun ω => c i * z i ω) μ := by
        refine Finset.sum_eq_single i ?_ ?_
        · intro j _ hji
          rw [covariance_const_mul_right,
            IndepFun.covariance_eq_zero (hindep (Ne.symm hji)) (hz i) (hz j)]
          ring
        · intro hi; exact absurd (Finset.mem_univ i) hi
    _ = c i * variance (z i) μ := by
        rw [covariance_const_mul_right, covariance_self ((hz i).aemeasurable), mul_comm]

/-! ### 系数向量的矩 -/

lemma sum_cSlope_zero (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) : ∑ i, cSlope x i = 0 := by
  simpa only [cSlope] using sum_coef_eq_zero (x := x) hn hS

lemma sum_cSlope_mul_x (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    ∑ i, cSlope x i * x i = 1 := by
  simpa only [cSlope] using sum_coef_mul_eq_one (x := x) hn hS

lemma sum_cSlope_sq (_hn : (n : ℝ) ≠ 0) (_hS : Sxx x ≠ 0) :
    ∑ i, cSlope x i ^ 2 = 1 / Sxx x := by
  calc ∑ i, cSlope x i ^ 2 = ∑ i, (1 / Sxx x ^ 2) * (x i - xbar x) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by simp only [cSlope]; ring
    _ = (1 / Sxx x ^ 2) * ∑ i, (x i - xbar x) ^ 2 := by rw [Finset.mul_sum]
    _ = (1 / Sxx x ^ 2) * Sxx x := by rw [← Sxx]
    _ = 1 / Sxx x := by field_simp

lemma sum_cSlope_mul_sub_xbar (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    ∑ i, cSlope x i * (x i - xbar x) = 1 := by
  calc ∑ i, cSlope x i * (x i - xbar x)
      = ∑ i, (cSlope x i * x i - xbar x * cSlope x i) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, cSlope x i * x i - xbar x * ∑ i, cSlope x i := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = 1 := by rw [sum_cSlope_mul_x hn hS, sum_cSlope_zero hn hS]; ring

lemma sum_cInt_zero (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) : ∑ i, cInt x i = 1 := by
  calc ∑ i, cInt x i = ∑ i, (1 / (n : ℝ) - xbar x * cSlope x i) :=
        Finset.sum_congr rfl fun i _ => rfl
    _ = (n : ℝ) * (1 / (n : ℝ)) - xbar x * ∑ i, cSlope x i := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_const_real]
    _ = 1 := by rw [sum_cSlope_zero hn hS]; field_simp; ring

lemma sum_cInt_mul_x (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    ∑ i, cInt x i * x i = 0 := by
  calc ∑ i, cInt x i * x i
      = ∑ i, ((1 / (n : ℝ)) * x i - xbar x * (cSlope x i * x i)) :=
        Finset.sum_congr rfl fun i _ => by simp only [cInt]; ring
    _ = (1 / (n : ℝ)) * ∑ i, x i - xbar x * ∑ i, cSlope x i * x i := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 0 := by rw [sum_cSlope_mul_x hn hS, xbar]; field_simp; ring

lemma sum_cInt_sq (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    ∑ i, cInt x i ^ 2 = 1 / (n : ℝ) + xbar x ^ 2 / Sxx x := by
  calc ∑ i, cInt x i ^ 2
      = ∑ i, ((1 / (n : ℝ)) ^ 2 - 2 * (1 / (n : ℝ)) * xbar x * cSlope x i
          + xbar x ^ 2 * cSlope x i ^ 2) :=
        Finset.sum_congr rfl fun i _ => by simp only [cInt]; ring
    _ = (n : ℝ) * (1 / (n : ℝ)) ^ 2 - 2 * (1 / (n : ℝ)) * xbar x * ∑ i, cSlope x i
          + xbar x ^ 2 * ∑ i, cSlope x i ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, sum_const_real]
    _ = 1 / (n : ℝ) + xbar x ^ 2 / Sxx x := by
        rw [sum_cSlope_zero hn hS, sum_cSlope_sq hn hS]
        field_simp
        ring

lemma sum_cInt_mul_cSlope (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    ∑ i, cInt x i * cSlope x i = -(xbar x / Sxx x) := by
  calc ∑ i, cInt x i * cSlope x i
      = ∑ i, ((1 / (n : ℝ)) * cSlope x i - xbar x * cSlope x i ^ 2) :=
        Finset.sum_congr rfl fun i _ => by simp only [cInt]; ring
    _ = (1 / (n : ℝ)) * ∑ i, cSlope x i - xbar x * ∑ i, cSlope x i ^ 2 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = -(xbar x / Sxx x) := by
        rw [sum_cSlope_zero hn hS, sum_cSlope_sq hn hS]; ring

/-! ### 估计量与线性组合 -/

lemma beta1Hat_eq_sum_cSlope (z : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    beta1Hat x z = ∑ i, cSlope x i * z i := by
  simpa only [cSlope] using beta1Hat_eq_sum x z hn hS

lemma beta0Hat_eq_sum_cInt (z : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    beta0Hat x z = ∑ i, cInt x i * z i := by
  have hy : ybar z = ∑ i, (1 / (n : ℝ)) * z i := by
    rw [ybar, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [beta0Hat, beta1Hat_eq_sum_cSlope z hn hS, hy, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [cInt]; ring

/-! ### 无偏性与方差 -/

/-- `E[β̂₁] = β₁`。 -/
theorem E_beta1Hat (M : SLRModel μ x y β0 β1 σ2) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    ∫ ω, beta1RV x y ω ∂μ = β1 := by
  simp only [beta1RV, integral_sum_coef (cSlope x) y
    (fun i => (M.memLp i).integrable (by norm_num))]
  calc ∑ i, cSlope x i * ∫ ω, y i ω ∂μ
      = ∑ i, cSlope x i * (β0 + β1 * x i) :=
        Finset.sum_congr rfl fun i _ => by rw [M.mean i]
    _ = ∑ i, (β0 * cSlope x i + β1 * (cSlope x i * x i)) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = β0 * ∑ i, cSlope x i + β1 * ∑ i, cSlope x i * x i := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = β1 := by rw [sum_cSlope_zero hn hS, sum_cSlope_mul_x hn hS]; ring

/-- `Var[β̂₁] = σ²/Sₓₓ`。 -/
theorem Var_beta1Hat (M : SLRModel μ x y β0 β1 σ2) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    variance (beta1RV x y) μ = σ2 / Sxx x := by
  rw [beta1RV, variance_sum_coef (cSlope x) y M.memLp M.indep]
  calc ∑ i, cSlope x i ^ 2 * variance (y i) μ = ∑ i, cSlope x i ^ 2 * σ2 :=
        Finset.sum_congr rfl fun i _ => by rw [M.varm i]
    _ = σ2 * ∑ i, cSlope x i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = σ2 / Sxx x := by rw [sum_cSlope_sq hn hS]; ring

/-- `E[β̂₀] = β₀`。 -/
theorem E_beta0Hat (M : SLRModel μ x y β0 β1 σ2) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    ∫ ω, beta0RV x y ω ∂μ = β0 := by
  simp only [beta0RV, integral_sum_coef (cInt x) y
    (fun i => (M.memLp i).integrable (by norm_num))]
  calc ∑ i, cInt x i * ∫ ω, y i ω ∂μ
      = ∑ i, cInt x i * (β0 + β1 * x i) :=
        Finset.sum_congr rfl fun i _ => by rw [M.mean i]
    _ = ∑ i, (β0 * cInt x i + β1 * (cInt x i * x i)) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = β0 * ∑ i, cInt x i + β1 * ∑ i, cInt x i * x i := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = β0 := by rw [sum_cInt_zero hn hS, sum_cInt_mul_x hn hS]; ring

/-- `Var[β̂₀] = σ²(1/n + x̄²/Sₓₓ)`。 -/
theorem Var_beta0Hat (M : SLRModel μ x y β0 β1 σ2) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    variance (beta0RV x y) μ = σ2 * (1 / (n : ℝ) + xbar x ^ 2 / Sxx x) := by
  rw [beta0RV, variance_sum_coef (cInt x) y M.memLp M.indep]
  calc ∑ i, cInt x i ^ 2 * variance (y i) μ = ∑ i, cInt x i ^ 2 * σ2 :=
        Finset.sum_congr rfl fun i _ => by rw [M.varm i]
    _ = σ2 * ∑ i, cInt x i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = σ2 * (1 / (n : ℝ) + xbar x ^ 2 / Sxx x) := by rw [sum_cInt_sq hn hS]

/-! ### 协方差 -/

lemma covariance_beta1Hat_y (M : SLRModel μ x y β0 β1 σ2) (i : Fin n) :
    covariance (y i) (linComb (cSlope x) y) μ = cSlope x i * σ2 := by
  simpa only [M.varm i] using covariance_single_sum (cSlope x) y M.memLp M.indep i

/-- `Cov[ȳ, β̂₁] = 0`。 -/
theorem cov_ybar_beta1Hat (M : SLRModel μ x y β0 β1 σ2) (hn : (n : ℝ) ≠ 0)
    (hS : Sxx x ≠ 0) : covariance (ybarRV y) (beta1RV x y) μ = 0 := by
  have hy : ybarRV y = ∑ i, (fun ω => (1 / (n : ℝ)) * y i ω) := by
    funext ω
    simp only [ybarRV, linComb, Finset.sum_apply]
  rw [hy]
  change covariance (∑ i, (fun ω => (1 / (n : ℝ)) * y i ω)) (linComb (cSlope x) y) μ = 0
  rw [covariance_sum_left (fun i => (M.memLp i).const_mul (1 / (n : ℝ)))
    (memLp_linComb (cSlope x) y M.memLp)]
  calc ∑ i, covariance (fun ω => (1 / (n : ℝ)) * y i ω) (linComb (cSlope x) y) μ
      = ∑ i, (1 / (n : ℝ)) * (cSlope x i * σ2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [covariance_const_mul_left, covariance_beta1Hat_y M i]
    _ = (1 / (n : ℝ)) * σ2 * ∑ i, cSlope x i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [sum_cSlope_zero hn hS]; ring

/-- `Cov[β̂₀, β̂₁] = -σ²x̄/Sₓₓ`。 -/
theorem cov_beta0Hat_beta1Hat (M : SLRModel μ x y β0 β1 σ2) (hn : (n : ℝ) ≠ 0)
    (hS : Sxx x ≠ 0) : covariance (beta0RV x y) (beta1RV x y) μ = -(σ2 * xbar x / Sxx x) := by
  have hb0 : beta0RV x y = ∑ i, (fun ω => cInt x i * y i ω) := by
    funext ω
    simp only [beta0RV, linComb, Finset.sum_apply]
  rw [hb0]
  change covariance (∑ i, (fun ω => cInt x i * y i ω)) (linComb (cSlope x) y) μ
    = -(σ2 * xbar x / Sxx x)
  rw [covariance_sum_left (fun i => (M.memLp i).const_mul (cInt x i))
    (memLp_linComb (cSlope x) y M.memLp)]
  calc ∑ i, covariance (fun ω => cInt x i * y i ω) (linComb (cSlope x) y) μ
      = ∑ i, (cInt x i * (cSlope x i * σ2)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [covariance_const_mul_left, covariance_beta1Hat_y M i]
    _ = σ2 * ∑ i, cInt x i * cSlope x i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = -(σ2 * xbar x / Sxx x) := by
        rw [sum_cInt_mul_cSlope hn hS]; ring

/-! ### Gauss–Markov -/

/-- 在一切线性无偏估计量中，`β̂₁` 的方差最小。 -/
theorem gauss_markov (M : SLRModel μ x y β0 β1 σ2) (hn : (n : ℝ) ≠ 0) (hS : 0 < Sxx x)
    (hσ : 0 < σ2) (c : Fin n → ℝ) (h1 : ∑ i, c i = 0) (h2 : ∑ i, c i * x i = 1) :
    σ2 / Sxx x ≤ variance (linComb c y) μ := by
  have hvar : variance (linComb c y) μ = σ2 * ∑ i, c i ^ 2 := by
    rw [variance_sum_coef c y M.memLp M.indep, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [M.varm i]; ring
  rw [hvar]
  have hshift : ∑ i, c i * (x i - xbar x) = 1 := by
    calc ∑ i, c i * (x i - xbar x) = ∑ i, (c i * x i - xbar x * c i) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, c i * x i - xbar x * ∑ i, c i := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 1 := by rw [h2, h1]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) c (fun i => x i - xbar x)
  rw [hshift] at hcs
  have hSxx : Sxx x = ∑ i, (x i - xbar x) ^ 2 := rfl
  have hcs' : (1 : ℝ) ≤ (∑ i, c i ^ 2) * Sxx x := by
    rw [hSxx]
    simpa using hcs
  have hle : 1 / Sxx x ≤ ∑ i, c i ^ 2 := by
    rw [div_le_iff₀ hS]
    exact hcs'
  calc σ2 / Sxx x = σ2 * (1 / Sxx x) := by ring
    _ ≤ σ2 * ∑ i, c i ^ 2 := mul_le_mul_of_nonneg_left hle (le_of_lt hσ)

end Mat314
