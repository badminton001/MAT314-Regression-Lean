/-
# 残差的性质

`e = My`，其中 `M = I - H` 对称且幂等。由此得到残差的均值、方差与协方差：
`E[eᵢ] = 0`、`Var(eᵢ) = σ²(1 - hᵢᵢ)`、`Cov(eᵢ, eⱼ) = -σ²hᵢⱼ`。
最后一条说明残差**不独立**——尽管观测误差是独立的。
-/
import Mat314.Ch03.Moments

namespace Mat314

open Finset MeasureTheory ProbabilityTheory
open Matrix
open scoped Matrix

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ### 残差矩阵 `M = I - H` -/

/-- `M` 对称。 -/
lemma residMat_transpose (X : Matrix (Fin n) (Fin p) ℝ) : (residMat X)ᵀ = residMat X := by
  rw [residMat, Matrix.transpose_sub, Matrix.transpose_one, hatMat_transpose]

/-- `HX = X`：帽子矩阵固定设计矩阵的列空间。 -/
lemma hatMat_mul_X (X : Matrix (Fin n) (Fin p) ℝ) (hX : IsUnit (Xᵀ * X).det) :
    hatMat X * X = X := by
  rw [hatMat, Matrix.mul_assoc (X * (Xᵀ * X)⁻¹) Xᵀ X,
    Matrix.mul_assoc X (Xᵀ * X)⁻¹ (Xᵀ * X), nonsing_inv_mul (A := Xᵀ * X) hX,
    Matrix.mul_one]

/-- `M` 的元素关于下标对称。 -/
lemma residMat_apply_comm (X : Matrix (Fin n) (Fin p) ℝ) (i j : Fin n) :
    residMat X i j = residMat X j i := by
  conv_lhs => rw [← residMat_transpose X]
  rw [Matrix.transpose_apply]

/-- `MX = 0`：残差与设计矩阵的列空间正交。 -/
lemma residMat_mul_X (X : Matrix (Fin n) (Fin p) ℝ) (hX : IsUnit (Xᵀ * X).det) :
    residMat X * X = 0 := by
  rw [residMat, Matrix.sub_mul, Matrix.one_mul, hatMat_mul_X X hX, sub_self]

/-- 模型含截距（全 `1` 向量在列空间中）时，残差之和为零。 -/
lemma resid_sum_eq_zero (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (hX : IsUnit (Xᵀ * X).det) (c : Fin p → ℝ) (h1 : X *ᵥ c = fun _ => 1) :
    ∑ i, residVec X y i = 0 := by
  have hone : ∑ i, residVec X y i = (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ residVec X y := by
    simp [dotProduct]
  rw [hone, resid_eq_residMat, Matrix.dotProduct_mulVec, vecMul_eq_mulVec_transpose,
    residMat_transpose, ← h1, mulVec_mulVec, residMat_mul_X X hX]
  simp

/-! ### 残差作为随机变量 -/

/-- 第 `i` 个残差，视为观测的线性组合。 -/
noncomputable def residMatRV (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → Ω → ℝ)
    (i : Fin n) : Ω → ℝ :=
  linComb (fun j => residMat X i j) y

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- 残差的随机变量形式逐点等于样本残差。 -/
lemma residMatRV_apply (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → Ω → ℝ)
    (i : Fin n) (ω : Ω) :
    residMatRV X y i ω = residVec X (fun k => y k ω) i := by
  have h : residVec X (fun k => y k ω) = residMat X *ᵥ (fun k => y k ω) :=
    resid_eq_residMat X _
  rw [h]
  simp only [residMatRV, linComb, Matrix.mulVec, dotProduct]

/-- `E[eᵢ] = 0`。 -/
theorem E_resid (M : MLRModel μ X y β σ2) (hX : IsUnit (Xᵀ * X).det) (i : Fin n) :
    ∫ ω, residMatRV X y i ω ∂μ = 0 := by
  have hint : ∑ j, residMat X i j * ∫ ω, y j ω ∂μ
      = ∑ j, residMat X i j * (X *ᵥ β) j :=
    Finset.sum_congr rfl fun j _ => by rw [M.mean j]
  simp only [residMatRV, integral_sum_coef _ y (fun k => (M.memLp k).integrable (by norm_num))]
  rw [hint]
  have hdot : ∑ j, residMat X i j * (X *ᵥ β) j = (residMat X *ᵥ (X *ᵥ β)) i := rfl
  rw [hdot, mulVec_mulVec, residMat_mul_X X hX]
  simp

/-- `Cov[eᵢ, eⱼ] = σ²Mᵢⱼ`。 -/
theorem Cov_resid (M : MLRModel μ X y β σ2) (hX : IsUnit (Xᵀ * X).det) (i j : Fin n) :
    covariance (residMatRV X y i) (residMatRV X y j) μ = σ2 * residMat X i j := by
  simp only [residMatRV, covariance_linComb _ _ y M.memLp M.indep]
  calc ∑ k, residMat X i k * residMat X j k * variance (y k) μ
      = ∑ k, residMat X i k * residMat X j k * σ2 :=
        Finset.sum_congr rfl fun k _ => by rw [M.varm k]
    _ = σ2 * ∑ k, residMat X i k * residMat X j k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = σ2 * (residMat X * residMat X) i j := by
        congr 1
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [residMat_apply_comm X j k]
    _ = σ2 * residMat X i j := by rw [residMat_mul_self X hX]

/-- `Var[eᵢ] = σ²(1 - hᵢᵢ)`。 -/
theorem Var_resid (M : MLRModel μ X y β σ2) (hX : IsUnit (Xᵀ * X).det) (i : Fin n) :
    variance (residMatRV X y i) μ = σ2 * (1 - hatMat X i i) := by
  have h := Cov_resid M hX i i
  simp only [residMatRV] at h
  rw [covariance_self (memLp_linComb _ y M.memLp).aemeasurable] at h
  rw [show residMatRV X y i = linComb (fun j => residMat X i j) y from rfl, h]
  simp [residMat]

/-- `Cov[eᵢ, eⱼ] = -σ²hᵢⱼ`（`i ≠ j`）。 -/
theorem Cov_resid_ne (M : MLRModel μ X y β σ2) (hX : IsUnit (Xᵀ * X).det)
    {i j : Fin n} (hij : i ≠ j) :
    covariance (residMatRV X y i) (residMatRV X y j) μ = -σ2 * hatMat X i j := by
  rw [Cov_resid M hX i j]
  simp [residMat, Matrix.sub_apply, hij]

/-- 残差之间不独立：只要 `hᵢⱼ ≠ 0` 且 `σ² ≠ 0`。 -/
theorem not_indepFun_resid (M : MLRModel μ X y β σ2) (hX : IsUnit (Xᵀ * X).det)
    {i j : Fin n} (hij : i ≠ j) (hσ : σ2 ≠ 0) (hh : hatMat X i j ≠ 0) :
    ¬ IndepFun (residMatRV X y i) (residMatRV X y j) μ := by
  intro h
  have hzero := h.covariance_eq_zero (memLp_linComb _ y M.memLp) (memLp_linComb _ y M.memLp)
  rw [Cov_resid_ne M hX hij] at hzero
  exact (mul_ne_zero (neg_ne_zero.mpr hσ) hh) hzero

/-! ### 残差平方和的均值 -/

/-- 残差平方和写成平方和。 -/
lemma SSE_eq_sum_sq (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    SSE X y (betaHat X y) = ∑ i, (residVec X y i) ^ 2 := by
  simp [SSE, residVec, fittedVec, dotProduct, pow_two]

/-- 残差平方和，视为随机变量。 -/
noncomputable def SSERV (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → Ω → ℝ) : Ω → ℝ :=
  fun ω => SSE X (fun k => y k ω) (betaHat X (fun k => y k ω))

/-- `E[eᵢ²] = σ²(1 - hᵢᵢ)`：由 `Var(eᵢ)` 与 `E[eᵢ] = 0` 合成。 -/
lemma integral_sq_residMatRV (M : MLRModel μ X y β σ2) (hX : IsUnit (Xᵀ * X).det)
    (i : Fin n) :
    ∫ ω, (residMatRV X y i ω) ^ 2 ∂μ = σ2 * (1 - hatMat X i i) := by
  have hmem : MemLp (residMatRV X y i) 2 μ := memLp_linComb _ y M.memLp
  have h := variance_eq_sub hmem
  rw [Var_resid M hX i, E_resid M hX i] at h
  simpa using h.symm

/-- `E[SS_Res] = (n - p)σ²`：自由度 `n - k - 1 = n - p` 的来源。 -/
theorem E_SSE (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → Ω → ℝ) (β : Fin p → ℝ)
    (σ2 : ℝ) (M : MLRModel μ X y β σ2) (hX : IsUnit (Xᵀ * X).det) :
    ∫ ω, SSERV X y ω ∂μ = ((n : ℝ) - (p : ℝ)) * σ2 := by
  have hpt : (fun ω => SSERV X y ω) = fun ω => ∑ i, (residMatRV X y i ω) ^ 2 := by
    funext ω
    simp only [SSERV, SSE_eq_sum_sq, residMatRV_apply]
  rw [hpt, integral_finsetSum]
  · calc ∑ i, ∫ ω, (residMatRV X y i ω) ^ 2 ∂μ = ∑ i, σ2 * (1 - hatMat X i i) :=
          Finset.sum_congr rfl fun i _ => integral_sq_residMatRV M hX i
    _ = σ2 * ∑ i, (1 - hatMat X i i) := by rw [Finset.mul_sum]
    _ = σ2 * (residMat X).trace := by
          rw [show (residMat X).trace = ∑ i, residMat X i i from rfl]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by simp [residMat]
    _ = ((n : ℝ) - (p : ℝ)) * σ2 := by rw [residMat_trace X hX]; ring
  · intro i _
    exact (memLp_linComb _ y M.memLp).integrable_sq

/-- `MS_Res = SS_Res/(n - p)` 无偏：`E[MS_Res] = σ²`。 -/
theorem E_MSRes' (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → Ω → ℝ) (β : Fin p → ℝ)
    (σ2 : ℝ) (M : MLRModel μ X y β σ2) (hX : IsUnit (Xᵀ * X).det)
    (hdf : (n : ℝ) - (p : ℝ) ≠ 0) :
    ∫ ω, SSERV X y ω / ((n : ℝ) - (p : ℝ)) ∂μ = σ2 := by
  have hdiv : ∀ ω, SSERV X y ω / ((n : ℝ) - (p : ℝ))
      = SSERV X y ω * ((n : ℝ) - (p : ℝ))⁻¹ := fun ω => by ring
  simp only [hdiv, integral_mul_const, E_SSE X y β σ2 M hX]
  calc ((n : ℝ) - (p : ℝ)) * σ2 * ((n : ℝ) - (p : ℝ))⁻¹
      = σ2 * (((n : ℝ) - (p : ℝ)) * ((n : ℝ) - (p : ℝ))⁻¹) := by ring
    _ = σ2 := by rw [mul_inv_cancel₀ hdf, mul_one]

end Mat314
