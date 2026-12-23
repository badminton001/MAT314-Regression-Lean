import Mat314.Ch04.Residuals

/-!
# 子模型与变量选择

从全模型 `y = X_pβ_p + X_rβ_r + ε` 删去 `r` 个回归量后，保留部分的最小二乘估计 `β̂_p`
满足 `E[β̂_p] = β_p + Aβ_r`、`Cov[β̂_p] = σ²(X_p′X_p)⁻¹` 与均方误差分解，残差平方和满足
`E[SS_Res] = β_r′X_r′M_pX_rβ_r + (n - p)σ²`，并给出子模型预测的偏差、方差与均方误差。
-/

namespace Mat314

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

/-! ### 偏差算子与代数恒等式 -/

section Algebra

variable {n p r : ℕ}
variable {Xp : Matrix (Fin n) (Fin p) ℝ} {Xr : Matrix (Fin n) (Fin r) ℝ}
variable {βp : Fin p → ℝ} {βr : Fin r → ℝ}

/-- 删去变量的偏差算子：`A = (X_p′X_p)⁻¹X_p′X_r`。 -/
noncomputable def biasMat (Xp : Matrix (Fin n) (Fin p) ℝ) (Xr : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin p) (Fin r) ℝ :=
  (Xpᵀ * Xp)⁻¹ * Xpᵀ * Xr

/-- 删去变量的平方偏差：`β_r′X_r′M_pX_rβ_r`（`M_p = I - H_p`）。 -/
noncomputable def biasSS (Xp : Matrix (Fin n) (Fin p) ℝ) (Xr : Matrix (Fin n) (Fin r) ℝ)
    (βr : Fin r → ℝ) : ℝ :=
  βr ⬝ᵥ ((Xrᵀ * residMat Xp * Xr) *ᵥ βr)

/-- 预测新观测的均方误差：`MSE(ŷ) = σ²[1 + x_p′(X_p′X_p)⁻¹x_p] + (x_p′Aβ_r - x_r′β_r)²`。 -/
noncomputable def predMSE (Xp : Matrix (Fin n) (Fin p) ℝ) (Xr : Matrix (Fin n) (Fin r) ℝ)
    (xp : Fin p → ℝ) (xr : Fin r → ℝ) (βr : Fin r → ℝ) (σ2 : ℝ) : ℝ :=
  σ2 * (1 + xp ⬝ᵥ ((Xpᵀ * Xp)⁻¹ *ᵥ xp))
    + (xp ⬝ᵥ (biasMat Xp Xr *ᵥ βr) - xr ⬝ᵥ βr) ^ 2

/-- `((X_p′X_p)⁻¹X_p′)X_p = I`。 -/
lemma coef_mul_Xp (hX : IsUnit (Xpᵀ * Xp).det) : ((Xpᵀ * Xp)⁻¹ * Xpᵀ) * Xp = 1 := by
  rw [Matrix.mul_assoc, nonsing_inv_mul (A := Xpᵀ * Xp) hX]

/-- `(X_p′X_p)⁻¹X_p′(X_pβ_p + X_rβ_r) = β_p + Aβ_r`。 -/
theorem coef_mul_mean_sub (hX : IsUnit (Xpᵀ * Xp).det) :
    ((Xpᵀ * Xp)⁻¹ * Xpᵀ) *ᵥ (Xp *ᵥ βp + Xr *ᵥ βr) = βp + biasMat Xp Xr *ᵥ βr := by
  rw [Matrix.mulVec_add, mulVec_mulVec, mulVec_mulVec, coef_mul_Xp hX, Matrix.one_mulVec]
  rfl

/-- `‖Au‖² = u′(A′A)u`。 -/
lemma dot_mulVec_self {m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (u : Fin m → ℝ) :
    (A *ᵥ u) ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ ((Aᵀ * A) *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]

/-- 平方偏差等于残差化后的范数平方：`β_r′X_r′M_pX_rβ_r = ‖M_pX_rβ_r‖²`。 -/
theorem biasSS_eq_norm (hX : IsUnit (Xpᵀ * Xp).det) :
    biasSS Xp Xr βr = (residMat Xp *ᵥ (Xr *ᵥ βr)) ⬝ᵥ (residMat Xp *ᵥ (Xr *ᵥ βr)) := by
  have hgram : (residMat Xp * Xr)ᵀ * (residMat Xp * Xr) = Xrᵀ * residMat Xp * Xr := by
    rw [Matrix.transpose_mul, residMat_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc Xrᵀ,
      residMat_mul_self Xp hX]
  rw [biasSS, mulVec_mulVec, dot_mulVec_self (residMat Xp * Xr) βr, hgram]

/-- 平方偏差非负：`β_r′X_r′M_pX_rβ_r ≥ 0`。 -/
theorem biasSS_nonneg (hX : IsUnit (Xpᵀ * Xp).det) : 0 ≤ biasSS Xp Xr βr := by
  rw [biasSS_eq_norm hX, dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- 残差生成矩阵的行平方和等于其对角元：`∑ₖ Mᵢₖ² = Mᵢᵢ`。 -/
lemma residMat_row_sq_sum (hX : IsUnit (Xpᵀ * Xp).det) (i : Fin n) :
    ∑ k, (residMat Xp i k) ^ 2 = residMat Xp i i := by
  have h : (residMat Xp * residMat Xp) i i = residMat Xp i i := by rw [residMat_mul_self Xp hX]
  rw [← h, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [residMat_apply_comm Xp k i, sq]

/-- 预测系数的平方和：`∑ᵢ (∑ⱼ (x_p)ⱼ((X_p′X_p)⁻¹X_p′)ⱼᵢ)² = x_p′(X_p′X_p)⁻¹x_p`。 -/
lemma sum_sq_predCoef (Xp : Matrix (Fin n) (Fin p) ℝ) (hX : IsUnit (Xpᵀ * Xp).det)
    (xp : Fin p → ℝ) :
    ∑ i, (∑ j, xp j * ((Xpᵀ * Xp)⁻¹ * Xpᵀ) j i) ^ 2 = xp ⬝ᵥ ((Xpᵀ * Xp)⁻¹ *ᵥ xp) := by
  set C := (Xpᵀ * Xp)⁻¹ * Xpᵀ
  have hvec : ∀ i, ∑ j, xp j * C j i = (Cᵀ *ᵥ xp) i := fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm (xp j) (C j i)
  have hdot : ∑ i, (∑ j, xp j * C j i) ^ 2 = (Cᵀ *ᵥ xp) ⬝ᵥ (Cᵀ *ᵥ xp) := by
    rw [dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [hvec i, sq]
  rw [hdot, dot_mulVec_self Cᵀ xp, Matrix.transpose_transpose, coef_mul_coef_transpose Xp hX]

end Algebra

/-! ### 预测值的随机变量形式 -/

section PredDefs

variable {n p : ℕ} {Ω : Type*}

/-- 子模型在 `x_p` 处的预测值：`ŷ = x_p′β̂_p`。 -/
noncomputable def predRV (Xp : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → Ω → ℝ)
    (xp : Fin p → ℝ) : Ω → ℝ :=
  fun ω => xp ⬝ᵥ betaHat Xp (fun i => y i ω)

/-- 预测值展开为观测值的线性组合。 -/
lemma predRV_eq_linComb (Xp : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → Ω → ℝ)
    (xp : Fin p → ℝ) :
    predRV Xp y xp = linComb (fun i => ∑ j, xp j * ((Xpᵀ * Xp)⁻¹ * Xpᵀ) j i) y := by
  funext ω
  simp only [predRV, linComb, dotProduct, betaHat_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end PredDefs

/-! ### 子模型与抽样性质 -/

section Moments

variable {n p r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Xp : Matrix (Fin n) (Fin p) ℝ} {Xr : Matrix (Fin n) (Fin r) ℝ}
variable {y : Fin n → Ω → ℝ} {βp : Fin p → ℝ} {βr : Fin r → ℝ} {σ2 : ℝ}

/-- 删去 `r` 个回归量后的子模型：观测均值 `X_pβ_p + X_rβ_r`、同方差 `σ²`、观测两两独立。 -/
structure SubsetModel (μ : Measure Ω) (Xp : Matrix (Fin n) (Fin p) ℝ)
    (Xr : Matrix (Fin n) (Fin r) ℝ) (y : Fin n → Ω → ℝ) (βp : Fin p → ℝ) (βr : Fin r → ℝ)
    (σ2 : ℝ) : Prop where
  memLp : ∀ i, MemLp (y i) 2 μ
  mean : ∀ i, ∫ ω, y i ω ∂μ = (Xp *ᵥ βp + Xr *ᵥ βr) i
  varm : ∀ i, variance (y i) μ = σ2
  indep : Pairwise fun i j => IndepFun (y i) (y j) μ

/-- 子模型下线性组合的期望：`E[∑ᵢ cᵢyᵢ] = ∑ᵢ cᵢ(X_pβ_p + X_rβ_r)ᵢ`。 -/
theorem integral_linComb_sub (M : SubsetModel μ Xp Xr y βp βr σ2) (c : Fin n → ℝ) :
    ∫ ω, linComb c y ω ∂μ = ∑ k, c k * (Xp *ᵥ βp + Xr *ᵥ βr) k := by
  rw [integral_sum_coef c y (fun i => (M.memLp i).integrable (by norm_num))]
  exact Finset.sum_congr rfl fun i _ => by rw [M.mean i]

/-- 子模型下线性组合的方差：`Var[∑ᵢ cᵢyᵢ] = σ²∑ᵢ cᵢ²`。 -/
theorem variance_linComb_sub (M : SubsetModel μ Xp Xr y βp βr σ2) (c : Fin n → ℝ) :
    variance (linComb c y) μ = σ2 * ∑ k, (c k) ^ 2 := by
  rw [variance_sum_coef c y M.memLp M.indep, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [M.varm i]; ring

/-- 子模型下线性组合平方的期望。 -/
lemma integral_sq_linComb_sub (M : SubsetModel μ Xp Xr y βp βr σ2) (c : Fin n → ℝ) :
    ∫ ω, (linComb c y ω) ^ 2 ∂μ
      = (∑ k, c k * (Xp *ᵥ βp + Xr *ᵥ βr) k) ^ 2 + σ2 * ∑ k, (c k) ^ 2 := by
  have h := variance_eq_sub (memLp_linComb c y M.memLp)
  change variance (linComb c y) μ
      = ∫ ω, (linComb c y ω) ^ 2 ∂μ - (∫ ω, linComb c y ω ∂μ) ^ 2 at h
  rw [variance_linComb_sub M c, integral_linComb_sub M c] at h
  linarith

/-! ### 估计量的期望、协方差与均方误差 -/

/-- 子模型估计量的期望：`E[β̂_p] = β_p + Aβ_r`。 -/
theorem E_betaHat_sub (M : SubsetModel μ Xp Xr y βp βr σ2) (hX : IsUnit (Xpᵀ * Xp).det)
    (j : Fin p) :
    ∫ ω, betaHatRV Xp y j ω ∂μ = βp j + (biasMat Xp Xr *ᵥ βr) j := by
  rw [betaHatRV, integral_linComb_sub M]
  change (((Xpᵀ * Xp)⁻¹ * Xpᵀ) *ᵥ (Xp *ᵥ βp + Xr *ᵥ βr)) j = _
  rw [coef_mul_mean_sub hX, Pi.add_apply]

/-- 当 `β_r = 0` 时，`β̂_p` 无偏。 -/
theorem E_betaHat_sub_eq (M : SubsetModel μ Xp Xr y βp βr σ2) (hX : IsUnit (Xpᵀ * Xp).det)
    (hβr : βr = 0) (j : Fin p) :
    ∫ ω, betaHatRV Xp y j ω ∂μ = βp j := by
  rw [E_betaHat_sub M hX j, hβr]
  simp

/-- 当 `X_p′X_r = 0` 时，`β̂_p` 无偏。 -/
theorem E_betaHat_sub_orth (M : SubsetModel μ Xp Xr y βp βr σ2) (hX : IsUnit (Xpᵀ * Xp).det)
    (horth : Xpᵀ * Xr = 0) (j : Fin p) :
    ∫ ω, betaHatRV Xp y j ω ∂μ = βp j := by
  rw [E_betaHat_sub M hX j]
  have hb : biasMat Xp Xr = 0 := by rw [biasMat, Matrix.mul_assoc, horth, Matrix.mul_zero]
  rw [hb]
  simp

/-- 子模型估计量的协方差：`Cov[β̂_pⱼ, β̂_pₗ] = σ²((X_p′X_p)⁻¹)ⱼₗ`。 -/
theorem Cov_betaHat_sub (M : SubsetModel μ Xp Xr y βp βr σ2) (hX : IsUnit (Xpᵀ * Xp).det)
    (j l : Fin p) :
    covariance (betaHatRV Xp y j) (betaHatRV Xp y l) μ = σ2 * ((Xpᵀ * Xp)⁻¹) j l := by
  rw [betaHatRV, betaHatRV, covariance_linComb _ _ y M.memLp M.indep]
  have h : ∑ k, ((Xpᵀ * Xp)⁻¹ * Xpᵀ) j k * ((Xpᵀ * Xp)⁻¹ * Xpᵀ) l k * variance (y k) μ
      = σ2 * ∑ k, ((Xpᵀ * Xp)⁻¹ * Xpᵀ) j k * ((Xpᵀ * Xp)⁻¹ * Xpᵀ) l k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [M.varm k]; ring
  rw [h, sum_coef_mul Xp j l hX]

/-- 子模型估计量的方差：`Var[β̂_pⱼ] = σ²((X_p′X_p)⁻¹)ⱼⱼ`。 -/
theorem Var_betaHat_sub (M : SubsetModel μ Xp Xr y βp βr σ2) (hX : IsUnit (Xpᵀ * Xp).det)
    (j : Fin p) :
    variance (betaHatRV Xp y j) μ = σ2 * ((Xpᵀ * Xp)⁻¹) j j := by
  have h := Cov_betaHat_sub M hX j j
  rw [betaHatRV, covariance_self (memLp_linComb _ y M.memLp).aemeasurable] at h
  exact h

/-- 子模型估计量的均方误差矩阵：`E[(β̂_p - β_p)(β̂_p - β_p)′] = σ²(X_p′X_p)⁻¹ + Aβ_rβ_r′A′`。 -/
theorem mse_betaHat_sub (M : SubsetModel μ Xp Xr y βp βr σ2) (hX : IsUnit (Xpᵀ * Xp).det)
    (j l : Fin p) :
    ∫ ω, (betaHatRV Xp y j ω - βp j) * (betaHatRV Xp y l ω - βp l) ∂μ
      = σ2 * ((Xpᵀ * Xp)⁻¹) j l + (biasMat Xp Xr *ᵥ βr) j * (biasMat Xp Xr *ᵥ βr) l := by
  have hZ : ∀ k, MemLp (betaHatRV Xp y k) 2 μ := fun _ => memLp_linComb _ y M.memLp
  have hmean : ∀ k, ∫ ω, (betaHatRV Xp y k ω - βp k) ∂μ = (biasMat Xp Xr *ᵥ βr) k := fun k => by
    rw [integral_sub ((hZ k).integrable (by norm_num)) (integrable_const _),
      integral_const, E_betaHat_sub M hX k]
    simp
  have hcov : covariance (fun ω => betaHatRV Xp y j ω - βp j)
      (fun ω => betaHatRV Xp y l ω - βp l) μ
      = covariance (betaHatRV Xp y j) (betaHatRV Xp y l) μ := by
    simp_rw [sub_eq_add_neg]
    rw [covariance_add_const_left ((hZ j).integrable (by norm_num)),
      covariance_add_const_right ((hZ l).integrable (by norm_num))]
  have hsub := covariance_eq_sub ((hZ j).sub (memLp_const (βp j))) ((hZ l).sub (memLp_const (βp l)))
  change covariance (fun ω => betaHatRV Xp y j ω - βp j)
      (fun ω => betaHatRV Xp y l ω - βp l) μ
      = ∫ ω, (betaHatRV Xp y j ω - βp j) * (betaHatRV Xp y l ω - βp l) ∂μ
        - (∫ ω, (betaHatRV Xp y j ω - βp j) ∂μ) * (∫ ω, (betaHatRV Xp y l ω - βp l) ∂μ) at hsub
  rw [hcov, hmean j, hmean l, Cov_betaHat_sub M hX j l] at hsub
  linarith

/-! ### 残差平方和与 `σ̂²` 的期望 -/

/-- 子模型残差平方和的期望：`E[SS_Res] = β_r′X_r′M_pX_rβ_r + (n - p)σ²`。 -/
theorem E_SSE_sub (M : SubsetModel μ Xp Xr y βp βr σ2) (hX : IsUnit (Xpᵀ * Xp).det) :
    ∫ ω, SSERV Xp y ω ∂μ = biasSS Xp Xr βr + ((n : ℝ) - (p : ℝ)) * σ2 := by
  have hpt : ∀ ω, SSERV Xp y ω = ∑ i, (residMatRV Xp y i ω) ^ 2 := fun ω => by
    simp only [SSERV, SSE_eq_sum_sq, residMatRV_apply]
  simp_rw [hpt]
  rw [integral_finsetSum]
  · have hterm : ∀ i, ∫ ω, (residMatRV Xp y i ω) ^ 2 ∂μ
        = ((residMat Xp *ᵥ (Xp *ᵥ βp + Xr *ᵥ βr)) i) ^ 2 + σ2 * residMat Xp i i := fun i => by
      rw [residMatRV, integral_sq_linComb_sub M (fun k => residMat Xp i k),
        residMat_row_sq_sum hX i]
      rfl
    have hsq : ∑ i, ((residMat Xp *ᵥ (Xp *ᵥ βp + Xr *ᵥ βr)) i) ^ 2 = biasSS Xp Xr βr := by
      have hsplit : residMat Xp *ᵥ (Xp *ᵥ βp + Xr *ᵥ βr) = residMat Xp *ᵥ (Xr *ᵥ βr) := by
        rw [Matrix.mulVec_add, mulVec_mulVec, residMat_mul_X Xp hX, Matrix.zero_mulVec, zero_add]
      rw [hsplit, biasSS_eq_norm hX, dotProduct]
      exact Finset.sum_congr rfl fun i _ => sq _
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsq]
    change biasSS Xp Xr βr + σ2 * (residMat Xp).trace = _
    rw [residMat_trace Xp hX]
    ring
  · intro i _
    exact (memLp_linComb _ y M.memLp).integrable_sq

/-- 子模型残差均方的期望：`E[σ̂²] = σ² + β_r′X_r′M_pX_rβ_r / (n - p)`。 -/
theorem E_sigmaHatSq_sub (M : SubsetModel μ Xp Xr y βp βr σ2) (hX : IsUnit (Xpᵀ * Xp).det)
    (hdf : (n : ℝ) - (p : ℝ) ≠ 0) :
    ∫ ω, SSERV Xp y ω / ((n : ℝ) - (p : ℝ)) ∂μ
      = σ2 + biasSS Xp Xr βr / ((n : ℝ) - (p : ℝ)) := by
  rw [integral_div, E_SSE_sub M hX]
  field_simp
  ring

/-- 子模型残差均方高估误差方差：`σ² ≤ E[σ̂²]`。 -/
theorem le_E_sigmaHatSq_sub (M : SubsetModel μ Xp Xr y βp βr σ2) (hX : IsUnit (Xpᵀ * Xp).det)
    (hdf : 0 < (n : ℝ) - (p : ℝ)) :
    σ2 ≤ ∫ ω, SSERV Xp y ω / ((n : ℝ) - (p : ℝ)) ∂μ := by
  rw [E_sigmaHatSq_sub M hX (ne_of_gt hdf)]
  exact le_add_of_nonneg_right (div_nonneg (biasSS_nonneg hX) (le_of_lt hdf))

/-! ### 预测性质 -/

/-- 子模型预测的期望：`E[ŷ] = x_p′β_p + x_p′Aβ_r`。 -/
theorem E_pred_sub (M : SubsetModel μ Xp Xr y βp βr σ2) (hX : IsUnit (Xpᵀ * Xp).det)
    (xp : Fin p → ℝ) :
    ∫ ω, predRV Xp y xp ω ∂μ = xp ⬝ᵥ βp + xp ⬝ᵥ (biasMat Xp Xr *ᵥ βr) := by
  rw [predRV_eq_linComb, integral_linComb_sub M]
  have h : ∑ i, (∑ j, xp j * ((Xpᵀ * Xp)⁻¹ * Xpᵀ) j i) * (Xp *ᵥ βp + Xr *ᵥ βr) i
      = xp ⬝ᵥ (((Xpᵀ * Xp)⁻¹ * Xpᵀ) *ᵥ (Xp *ᵥ βp + Xr *ᵥ βr)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, dotProduct, Matrix.mulVec]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h, coef_mul_mean_sub hX, dotProduct_add]

/-- 子模型预测的偏差：`E[ŷ] - E[y_new] = x_p′Aβ_r - x_r′β_r`。 -/
theorem pred_bias_sub (M : SubsetModel μ Xp Xr y βp βr σ2) (hX : IsUnit (Xpᵀ * Xp).det)
    (xp : Fin p → ℝ) (xr : Fin r → ℝ) :
    (∫ ω, predRV Xp y xp ω ∂μ) - (xp ⬝ᵥ βp + xr ⬝ᵥ βr)
      = xp ⬝ᵥ (biasMat Xp Xr *ᵥ βr) - xr ⬝ᵥ βr := by
  rw [E_pred_sub M hX xp]
  ring

/-- 子模型预测值的方差：`Var[ŷ] = σ²x_p′(X_p′X_p)⁻¹x_p`。 -/
theorem Var_pred_sub (M : SubsetModel μ Xp Xr y βp βr σ2) (hX : IsUnit (Xpᵀ * Xp).det)
    (xp : Fin p → ℝ) :
    variance (predRV Xp y xp) μ = σ2 * (xp ⬝ᵥ ((Xpᵀ * Xp)⁻¹ *ᵥ xp)) := by
  rw [predRV_eq_linComb, variance_linComb_sub M, sum_sq_predCoef Xp hX xp]

/-- 预测均方误差分解：`MSE(ŷ) = Var[ŷ] + σ² + 偏差²`。 -/
theorem predMSE_eq (M : SubsetModel μ Xp Xr y βp βr σ2) (hX : IsUnit (Xpᵀ * Xp).det)
    (xp : Fin p → ℝ) (xr : Fin r → ℝ) :
    predMSE Xp Xr xp xr βr σ2
      = variance (predRV Xp y xp) μ + σ2
        + (∫ ω, predRV Xp y xp ω ∂μ - (xp ⬝ᵥ βp + xr ⬝ᵥ βr)) ^ 2 := by
  rw [predMSE, Var_pred_sub M hX xp, pred_bias_sub M hX xp xr]
  ring

end Moments

end Mat314
