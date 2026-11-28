/-
# 回归系数的抽样性质

`β̂` 的每个分量都是观测值的线性组合。把 `E[y] = Xβ`、`Var(y) = σ²` 代入
Chapter 2 的线性组合引擎，得到无偏性与协方差矩阵 `σ²(X′X)⁻¹`。
-/
import Mat314.Ch02.Moments
import Mat314.Ch03.Matrix

namespace Mat314

open Finset MeasureTheory ProbabilityTheory
open Matrix
open scoped Matrix

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- 多元线性回归的随机模型：二阶矩有限、均值在回归面上、方差同为 `σ²`、观测相互独立。 -/
structure MLRModel (μ : Measure Ω) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → Ω → ℝ)
    (β : Fin p → ℝ) (σ2 : ℝ) : Prop where
  memLp : ∀ i, MemLp (y i) 2 μ
  mean : ∀ i, ∫ ω, y i ω ∂μ = (X *ᵥ β) i
  varm : ∀ i, variance (y i) μ = σ2
  indep : Pairwise fun i j => IndepFun (y i) (y j) μ

/-- 第 `j` 个系数的估计量，视为随机变量。 -/
noncomputable def betaHatRV (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → Ω → ℝ)
    (j : Fin p) : Ω → ℝ :=
  linComb (fun k => ((Xᵀ * X)⁻¹ * Xᵀ) j k) y

/-- `β̂` 写成矩阵与观测向量的乘积。 -/
lemma betaHat_eq_mulVec (X : Matrix (Fin n) (Fin p) ℝ) (z : Fin n → ℝ) :
    betaHat X z = ((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ z := by
  rw [betaHat, ← mulVec_mulVec]

/-- `β̂` 按分量展开成一次和。 -/
lemma betaHat_apply (X : Matrix (Fin n) (Fin p) ℝ) (z : Fin n → ℝ) (j : Fin p) :
    betaHat X z j = ∑ k, ((Xᵀ * X)⁻¹ * Xᵀ) j k * z k := by
  rw [betaHat_eq_mulVec]
  rfl

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- `β̂` 的随机变量形式逐点等于样本形式。 -/
lemma betaHatRV_apply (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → Ω → ℝ)
    (j : Fin p) (ω : Ω) :
    betaHatRV X y j ω = betaHat X (fun k => y k ω) j := by
  simp only [betaHatRV, linComb, betaHat_apply]

/-- 系数矩阵与其转置之积等于 `(X′X)⁻¹`。 -/
lemma coef_mul_coef_transpose (X : Matrix (Fin n) (Fin p) ℝ) (hX : IsUnit (Xᵀ * X).det) :
    ((Xᵀ * X)⁻¹ * Xᵀ) * ((Xᵀ * X)⁻¹ * Xᵀ)ᵀ = (Xᵀ * X)⁻¹ := by
  have hAt : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, hAt]
  rw [← Matrix.mul_assoc ((Xᵀ * X)⁻¹ * Xᵀ) X ((Xᵀ * X)⁻¹)]
  rw [Matrix.mul_assoc (Xᵀ * X)⁻¹ Xᵀ X]
  rw [nonsing_inv_mul (A := Xᵀ * X) hX, Matrix.one_mul]

/-- `∑ k, ((XᵀX)⁻¹Xᵀ) j k · (Xβ) k = β j`。 -/
lemma sum_coef_mul_mean (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ) (j : Fin p)
    (hX : IsUnit (Xᵀ * X).det) :
    ∑ k : Fin n, ((Xᵀ * X)⁻¹ * Xᵀ) j k * (X *ᵥ β) k = β j := by
  have hMX : ((Xᵀ * X)⁻¹ * Xᵀ) * X = 1 := by
    rw [Matrix.mul_assoc ((Xᵀ * X)⁻¹) Xᵀ X, nonsing_inv_mul (A := Xᵀ * X) hX]
  calc ∑ k : Fin n, ((Xᵀ * X)⁻¹ * Xᵀ) j k * (X *ᵥ β) k
      = ∑ k : Fin n, ((Xᵀ * X)⁻¹ * Xᵀ) j k * ∑ l, X k l * β l := by
        simp only [Matrix.mulVec, dotProduct]
    _ = ∑ k : Fin n, ∑ l, ((Xᵀ * X)⁻¹ * Xᵀ) j k * (X k l * β l) := by
        exact Finset.sum_congr rfl fun k _ => Finset.mul_sum ..
    _ = ∑ l, ∑ k : Fin n, ((Xᵀ * X)⁻¹ * Xᵀ) j k * (X k l * β l) := by
        rw [Finset.sum_comm]
    _ = ∑ l, (∑ k : Fin n, ((Xᵀ * X)⁻¹ * Xᵀ) j k * X k l) * β l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ l, (1 : Matrix (Fin p) (Fin p) ℝ) j l * β l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← hMX, ← Matrix.mul_apply]
    _ = β j := by
        simp [Matrix.one_apply, Finset.sum_ite_eq]

/-- 系数向量的内积：`∑ k, cⱼₖcₗₖ = ((XᵀX)⁻¹)ⱼₗ`。 -/
lemma sum_coef_mul (X : Matrix (Fin n) (Fin p) ℝ) (j l : Fin p) (hX : IsUnit (Xᵀ * X).det) :
    ∑ k : Fin n, ((Xᵀ * X)⁻¹ * Xᵀ) j k * ((Xᵀ * X)⁻¹ * Xᵀ) l k = ((Xᵀ * X)⁻¹) j l := by
  calc ∑ k : Fin n, ((Xᵀ * X)⁻¹ * Xᵀ) j k * ((Xᵀ * X)⁻¹ * Xᵀ) l k
      = ∑ k : Fin n, ((Xᵀ * X)⁻¹ * Xᵀ) j k * ((Xᵀ * X)⁻¹ * Xᵀ)ᵀ k l := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.transpose_apply]
    _ = (((Xᵀ * X)⁻¹ * Xᵀ) * ((Xᵀ * X)⁻¹ * Xᵀ)ᵀ) j l := by
        rw [Matrix.mul_apply]
    _ = ((Xᵀ * X)⁻¹) j l := by rw [coef_mul_coef_transpose X hX]

/-- 独立观测下，两个线性组合的协方差只累加同项。 -/
lemma covariance_linComb (c d : Fin n → ℝ) (z : Fin n → Ω → ℝ) (hz : ∀ i, MemLp (z i) 2 μ)
    (hindep : Pairwise fun i j => IndepFun (z i) (z j) μ) :
    covariance (linComb c z) (linComb d z) μ = ∑ i, c i * d i * variance (z i) μ := by
  rw [linComb_eq_sum, covariance_sum_left (fun i => (hz i).const_mul (c i))
    (memLp_linComb d z hz)]
  calc ∑ i, covariance (fun ω => c i * z i ω) (linComb d z) μ
      = ∑ i, c i * (d i * variance (z i) μ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [covariance_const_mul_left, covariance_single_sum d z hz hindep i]
    _ = ∑ i, c i * d i * variance (z i) μ :=
        Finset.sum_congr rfl fun i _ => by ring

/-- 无偏性：`E[β̂ⱼ] = βⱼ`。 -/
theorem E_betaHat (M : MLRModel μ X y β σ2) (hX : IsUnit (Xᵀ * X).det) (j : Fin p) :
    ∫ ω, betaHatRV X y j ω ∂μ = β j := by
  simp only [betaHatRV, integral_sum_coef (fun k => ((Xᵀ * X)⁻¹ * Xᵀ) j k) y
    (fun i => (M.memLp i).integrable (by norm_num))]
  calc ∑ k, ((Xᵀ * X)⁻¹ * Xᵀ) j k * ∫ ω, y k ω ∂μ
      = ∑ k, ((Xᵀ * X)⁻¹ * Xᵀ) j k * (X *ᵥ β) k :=
        Finset.sum_congr rfl fun k _ => by rw [M.mean k]
    _ = β j := sum_coef_mul_mean X β j hX

/-- 协方差矩阵：`Cov[β̂ⱼ, β̂ₗ] = σ²((X′X)⁻¹)ⱼₗ`。 -/
theorem Cov_betaHat (M : MLRModel μ X y β σ2) (hX : IsUnit (Xᵀ * X).det) (j l : Fin p) :
    covariance (betaHatRV X y j) (betaHatRV X y l) μ = σ2 * ((Xᵀ * X)⁻¹) j l := by
  simp only [betaHatRV, covariance_linComb _ _ y M.memLp M.indep]
  calc ∑ k, ((Xᵀ * X)⁻¹ * Xᵀ) j k * ((Xᵀ * X)⁻¹ * Xᵀ) l k * variance (y k) μ
      = ∑ k, ((Xᵀ * X)⁻¹ * Xᵀ) j k * ((Xᵀ * X)⁻¹ * Xᵀ) l k * σ2 :=
        Finset.sum_congr rfl fun k _ => by rw [M.varm k]
    _ = σ2 * ∑ k, ((Xᵀ * X)⁻¹ * Xᵀ) j k * ((Xᵀ * X)⁻¹ * Xᵀ) l k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = σ2 * ((Xᵀ * X)⁻¹) j l := by rw [sum_coef_mul X j l hX]

/-- 对角元：`Var[β̂ⱼ] = σ²((X′X)⁻¹)ⱼⱼ`。 -/
theorem Var_betaHat (M : MLRModel μ X y β σ2) (hX : IsUnit (Xᵀ * X).det) (j : Fin p) :
    variance (betaHatRV X y j) μ = σ2 * ((Xᵀ * X)⁻¹) j j := by
  have h := Cov_betaHat M hX j j
  simp only [betaHatRV] at h
  rw [covariance_self (memLp_linComb _ y M.memLp).aemeasurable] at h
  simpa only [betaHatRV] using h

end Mat314
