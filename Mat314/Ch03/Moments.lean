import Mat314.Ch02.Moments
import Mat314.Ch03.Matrix

/-!
# 多元线性回归系数的抽样性质

将 `β̂` 的每个分量表示为观测值的线性组合，证明其无偏性与协方差矩阵 `σ²(X′X)⁻¹`。
-/

namespace Mat314

open Finset MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

/-! ### 系数矩阵的代数性质 -/

section MatrixAlgebra

variable {n p : ℕ} {Ω : Type*}

/-- 第 `j` 个回归系数估计量的随机变量形式。 -/
noncomputable def betaHatRV (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → Ω → ℝ)
    (j : Fin p) : Ω → ℝ :=
  linComb (fun k => ((Xᵀ * X)⁻¹ * Xᵀ) j k) y

/-- `β̂ = ((X′X)⁻¹X′)y`。 -/
lemma betaHat_eq_mulVec (X : Matrix (Fin n) (Fin p) ℝ) (z : Fin n → ℝ) :
    betaHat X z = ((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ z := by
  rw [betaHat, ← mulVec_mulVec]

/-- `β̂` 按分量展开为观测值的线性组合。 -/
lemma betaHat_apply (X : Matrix (Fin n) (Fin p) ℝ) (z : Fin n → ℝ) (j : Fin p) :
    betaHat X z j = ∑ k, ((Xᵀ * X)⁻¹ * Xᵀ) j k * z k := by
  rw [betaHat_eq_mulVec]
  rfl

/-- `β̂` 的随机变量形式逐点等于样本估计量。 -/
lemma betaHatRV_apply (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → Ω → ℝ)
    (j : Fin p) (ω : Ω) :
    betaHatRV X y j ω = betaHat X (fun k => y k ω) j := by
  simp only [betaHatRV, linComb, betaHat_apply]

/-- 系数矩阵与其转置之积：`((X′X)⁻¹X′)((X′X)⁻¹X′)′ = (X′X)⁻¹`。 -/
lemma coef_mul_coef_transpose (X : Matrix (Fin n) (Fin p) ℝ) (hX : IsUnit (Xᵀ * X).det) :
    ((Xᵀ * X)⁻¹ * Xᵀ) * ((Xᵀ * X)⁻¹ * Xᵀ)ᵀ = (Xᵀ * X)⁻¹ := by
  have hAt : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, hAt, ← Matrix.mul_assoc,
    Matrix.mul_assoc (Xᵀ * X)⁻¹ Xᵀ X, nonsing_inv_mul (A := Xᵀ * X) hX, Matrix.one_mul]

/-- `∑ₖ cⱼₖ(Xβ)ₖ = βⱼ`，其中 `c = (X′X)⁻¹X′`。 -/
lemma sum_coef_mul_mean (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ) (j : Fin p)
    (hX : IsUnit (Xᵀ * X).det) :
    ∑ k : Fin n, ((Xᵀ * X)⁻¹ * Xᵀ) j k * (X *ᵥ β) k = β j := by
  have hMX : ((Xᵀ * X)⁻¹ * Xᵀ) * X = 1 := by
    rw [Matrix.mul_assoc, nonsing_inv_mul (A := Xᵀ * X) hX]
  change (((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ (X *ᵥ β)) j = β j
  rw [mulVec_mulVec, hMX, one_mulVec]

/-- 系数向量内积：`∑ₖ cⱼₖcₗₖ = ((X′X)⁻¹)ⱼₗ`。 -/
lemma sum_coef_mul (X : Matrix (Fin n) (Fin p) ℝ) (j l : Fin p) (hX : IsUnit (Xᵀ * X).det) :
    ∑ k : Fin n, ((Xᵀ * X)⁻¹ * Xᵀ) j k * ((Xᵀ * X)⁻¹ * Xᵀ) l k = ((Xᵀ * X)⁻¹) j l := by
  calc ∑ k : Fin n, ((Xᵀ * X)⁻¹ * Xᵀ) j k * ((Xᵀ * X)⁻¹ * Xᵀ) l k
      = ∑ k : Fin n, ((Xᵀ * X)⁻¹ * Xᵀ) j k * ((Xᵀ * X)⁻¹ * Xᵀ)ᵀ k l := by
        simp only [Matrix.transpose_apply]
    _ = (((Xᵀ * X)⁻¹ * Xᵀ) * ((Xᵀ * X)⁻¹ * Xᵀ)ᵀ) j l := by rw [Matrix.mul_apply]
    _ = ((Xᵀ * X)⁻¹) j l := by rw [coef_mul_coef_transpose X hX]

end MatrixAlgebra

/-! ### 多元线性回归模型与估计量的矩 -/

section MLRMoments

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → Ω → ℝ} {β : Fin p → ℝ} {σ2 : ℝ}

/-- 多元线性回归的随机模型：二阶矩有限、均值在回归面上、同方差 `σ²`、观测两两独立。 -/
structure MLRModel (μ : Measure Ω) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → Ω → ℝ)
    (β : Fin p → ℝ) (σ2 : ℝ) : Prop where
  memLp : ∀ i, MemLp (y i) 2 μ
  mean : ∀ i, ∫ ω, y i ω ∂μ = (X *ᵥ β) i
  varm : ∀ i, variance (y i) μ = σ2
  indep : Pairwise fun i j => IndepFun (y i) (y j) μ

/-- 无偏性：`E[β̂ⱼ] = βⱼ`。 -/
theorem E_betaHat (M : MLRModel μ X y β σ2) (hX : IsUnit (Xᵀ * X).det) (j : Fin p) :
    ∫ ω, betaHatRV X y j ω ∂μ = β j := by
  rw [betaHatRV, integral_sum_coef _ y (fun i => (M.memLp i).integrable (by norm_num))]
  calc ∑ k, ((Xᵀ * X)⁻¹ * Xᵀ) j k * ∫ ω, y k ω ∂μ
      = ∑ k, ((Xᵀ * X)⁻¹ * Xᵀ) j k * (X *ᵥ β) k :=
        Finset.sum_congr rfl fun k _ => by rw [M.mean k]
    _ = β j := sum_coef_mul_mean X β j hX

/-- 协方差矩阵：`Cov[β̂ⱼ, β̂ₗ] = σ²((X′X)⁻¹)ⱼₗ`。 -/
theorem Cov_betaHat (M : MLRModel μ X y β σ2) (hX : IsUnit (Xᵀ * X).det) (j l : Fin p) :
    covariance (betaHatRV X y j) (betaHatRV X y l) μ = σ2 * ((Xᵀ * X)⁻¹) j l := by
  rw [betaHatRV, betaHatRV, covariance_linComb _ _ y M.memLp M.indep]
  have h : ∑ k, ((Xᵀ * X)⁻¹ * Xᵀ) j k * ((Xᵀ * X)⁻¹ * Xᵀ) l k * variance (y k) μ
      = σ2 * ∑ k, ((Xᵀ * X)⁻¹ * Xᵀ) j k * ((Xᵀ * X)⁻¹ * Xᵀ) l k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [M.varm k]; ring
  rw [h, sum_coef_mul X j l hX]

/-- 方差：`Var[β̂ⱼ] = σ²((X′X)⁻¹)ⱼⱼ`。 -/
theorem Var_betaHat (M : MLRModel μ X y β σ2) (hX : IsUnit (Xᵀ * X).det) (j : Fin p) :
    variance (betaHatRV X y j) μ = σ2 * ((Xᵀ * X)⁻¹) j j := by
  have h := Cov_betaHat M hX j j
  rw [betaHatRV, covariance_self (memLp_linComb _ y M.memLp).aemeasurable] at h
  exact h

end MLRMoments

end Mat314
