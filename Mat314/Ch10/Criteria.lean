import Mat314.Ch04.Press
import Mat314.Ch10.Subset

/-!
# 子模型选择的准则

子模型的判定系数 `R²_p`、调整判定系数 `R²_Adj,p`、残差均方 `MS_Res` 与 Mallows `C_p`：
调整 `R²` 与 `MS_Res` 对同一数据给出相同的模型排序；无偏模型的 `C_p` 落在 `C_p = p` 上，
以真值 `σ²` 代入时 `E[C_p] = p + β_r′X_r′M_pX_rβ_r / σ²`。正态误差下 `-2ℓ(σ̂²)` 展开为
`n ln(2π) + n ln(SS_Res/n) + n`，故 OLS 形式的 AIC、BIC 与它只差与模型无关的常数。
-/

namespace Mat314

open Finset MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

variable {n p q r : ℕ}

/-! ### 定义 -/

/-- 子模型的残差平方和 `SS_Res`。 -/
noncomputable def SSResSub (Xp : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  SSE Xp y (betaHat Xp y)

/-- 子模型的残差均方 `MS_Res = SS_Res / (n - p)`。 -/
noncomputable def msResSub (Xp : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  SSResSub Xp y / ((n : ℝ) - (p : ℝ))

/-- 子模型的判定系数 `R²_p = 1 - SS_Res / SS_T`。 -/
noncomputable abbrev R2sub (Xp : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (ssT : ℝ) : ℝ :=
  R2fit Xp y ssT

/-- 调整判定系数 `R²_Adj,p = 1 - ((n - 1)/(n - p))(1 - R²_p)`。 -/
noncomputable def adjR2 (Xp : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (ssT : ℝ) : ℝ :=
  1 - ((n : ℝ) - 1) / ((n : ℝ) - (p : ℝ)) * (1 - R2sub Xp y ssT)

/-- Mallows 的 `C_p = SS_Res / MS_Res(全模型) - n + 2p`。 -/
noncomputable def mallowsCp (Xp : Matrix (Fin n) (Fin p) ℝ) (Xf : Matrix (Fin n) (Fin q) ℝ)
    (y : Fin n → ℝ) : ℝ :=
  SSResSub Xp y / msResSub Xf y - (n : ℝ) + 2 * (p : ℝ)

/-- 以真值 `σ²` 代替 `MS_Res(全模型)` 时的 `C_p`：`Γ_p = SS_Res / σ² - n + 2p`。 -/
noncomputable def gammaP (Xp : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (σ2 : ℝ) : ℝ :=
  SSResSub Xp y / σ2 - (n : ℝ) + 2 * (p : ℝ)

/-- 子模型的 PRESS 统计量 `PRESS_p`。 -/
noncomputable abbrev pressSub (Xp : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  PRESS Xp y

/-- 正态误差模型的对数似然：`ℓ(σ²) = -(n/2)ln(2π) - (n/2)ln σ² - SS_Res/(2σ²)`。 -/
noncomputable def normalLogLik (n : ℕ) (ssRes σ2 : ℝ) : ℝ :=
  -((n : ℝ) / 2) * Real.log (2 * Real.pi) - ((n : ℝ) / 2) * Real.log σ2
    - ssRes / (2 * σ2)

/-- AIC 的 OLS 形式：`AIC = n ln(SS_Res/n) + 2p`。 -/
noncomputable def aic (n : ℕ) (ssRes : ℝ) (p : ℕ) : ℝ :=
  (n : ℝ) * Real.log (ssRes / (n : ℝ)) + 2 * (p : ℝ)

/-- BIC 的 OLS 形式（Schwarz）：`BIC = n ln(SS_Res/n) + p ln n`。 -/
noncomputable def bic (n : ℕ) (ssRes : ℝ) (p : ℕ) : ℝ :=
  (n : ℝ) * Real.log (ssRes / (n : ℝ)) + (p : ℝ) * Real.log (n : ℝ)

/-! ### 判定系数与残差均方 -/

/-- 判定系数的定义式。 -/
theorem R2sub_eq (Xp : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (ssT : ℝ) :
    R2sub Xp y ssT = 1 - SSResSub Xp y / ssT := rfl

/-- 调整判定系数的等价写法：`1 - R²_Adj,p = (n - 1)MS_Res / SS_T`。 -/
theorem one_sub_adjR2 (Xp : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (ssT : ℝ)
    (hnp : (n : ℝ) - (p : ℝ) ≠ 0) (hT : ssT ≠ 0) :
    1 - adjR2 Xp y ssT = ((n : ℝ) - 1) * msResSub Xp y / ssT := by
  simp only [adjR2, R2sub_eq, msResSub, SSResSub]
  field_simp
  ring

/-- 调整 `R²` 与 `MS_Res` 两个准则等价：`R²_Adj` 大 `↔` `MS_Res` 小。 -/
theorem adjR2_le_iff_msResSub_ge (Xp : Matrix (Fin n) (Fin p) ℝ)
    (Xq : Matrix (Fin n) (Fin q) ℝ) (y : Fin n → ℝ) (ssT : ℝ)
    (hnp : (n : ℝ) - (p : ℝ) ≠ 0) (hnq : (n : ℝ) - (q : ℝ) ≠ 0) (hT : 0 < ssT) (hn : 1 < n) :
    adjR2 Xp y ssT ≤ adjR2 Xq y ssT ↔ msResSub Xq y ≤ msResSub Xp y := by
  have h1 := one_sub_adjR2 Xp y ssT hnp (ne_of_gt hT)
  have h2 := one_sub_adjR2 Xq y ssT hnq (ne_of_gt hT)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have h : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmul : ((n : ℝ) - 1) * msResSub Xq y / ssT ≤ ((n : ℝ) - 1) * msResSub Xp y / ssT
      ↔ msResSub Xq y ≤ msResSub Xp y := by
    rw [div_le_div_iff_of_pos_right hT]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  constructor
  · intro h
    have h' : 1 - adjR2 Xq y ssT ≤ 1 - adjR2 Xp y ssT := by linarith
    rw [h1, h2] at h'
    exact hmul.mp h'
  · intro h
    have h' : ((n : ℝ) - 1) * msResSub Xq y / ssT
        ≤ ((n : ℝ) - 1) * msResSub Xp y / ssT := hmul.mpr h
    rw [← h1, ← h2] at h'
    linarith

/-- 调整判定系数不超过判定系数：`R²_Adj,p ≤ R²_p`。 -/
theorem adjR2_le_R2 (Xp : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (ssT : ℝ)
    (hp : 1 ≤ p) (hpn : p < n) (hT : 0 < ssT) :
    adjR2 Xp y ssT ≤ R2sub Xp y ssT := by
  have hnp : (n : ℝ) - (p : ℝ) ≠ 0 := by
    have h : (p : ℝ) < (n : ℝ) := by exact_mod_cast hpn
    linarith
  have h1 := one_sub_adjR2 Xp y ssT hnp (ne_of_gt hT)
  have h2 : 1 - R2sub Xp y ssT = SSResSub Xp y / ssT := by
    rw [R2sub_eq]
    ring
  have hSS : 0 ≤ SSResSub Xp y := by
    rw [SSResSub, SSE_eq_sum_sq]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hdiff : (1 - adjR2 Xp y ssT) - (1 - R2sub Xp y ssT)
      = ((p : ℝ) - 1) * SSResSub Xp y / (((n : ℝ) - (p : ℝ)) * ssT) := by
    rw [h1, h2, msResSub]
    field_simp
    ring
  have hnum : 0 ≤ ((p : ℝ) - 1) * SSResSub Xp y := by
    have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
      have h : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    exact mul_nonneg hp1 hSS
  have hden : 0 < ((n : ℝ) - (p : ℝ)) * ssT := by
    have h : (p : ℝ) < (n : ℝ) := by exact_mod_cast hpn
    exact mul_pos (by linarith) hT
  have hnonneg : 0 ≤ (1 - adjR2 Xp y ssT) - (1 - R2sub Xp y ssT) := by
    rw [hdiff]
    exact div_nonneg hnum (le_of_lt hden)
  linarith

/-- 从 `k` 个候选回归量中保留 `m` 个，共有 `C(k, m)` 种子模型。 -/
theorem card_submodels (k m : ℕ) :
    (Finset.powersetCard m (Finset.univ : Finset (Fin k))).card = Nat.choose k m := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Mallows 的 `C_p` -/

/-- 无偏（`SS_Res = (n - p)MS_Res(全模型)`）时 `C_p` 落在直线 `C_p = p` 上。 -/
theorem mallowsCp_eq_of_bias_zero (Xp : Matrix (Fin n) (Fin p) ℝ)
    (Xf : Matrix (Fin n) (Fin q) ℝ) (y : Fin n → ℝ)
    (h : SSResSub Xp y = ((n : ℝ) - (p : ℝ)) * msResSub Xf y) (h0 : msResSub Xf y ≠ 0) :
    mallowsCp Xp Xf y = (p : ℝ) := by
  simp only [mallowsCp, h]
  field_simp
  ring

/-- 用真值 `σ²` 代替 `MS_Res(全模型)` 时 `C_p = Γ_p`。 -/
theorem mallowsCp_eq_gammaP (Xp : Matrix (Fin n) (Fin p) ℝ) (Xf : Matrix (Fin n) (Fin q) ℝ)
    (y : Fin n → ℝ) (σ2 : ℝ) (h : msResSub Xf y = σ2) :
    mallowsCp Xp Xf y = gammaP Xp y σ2 := by
  simp only [mallowsCp, gammaP, h]

section GammaP

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Xp : Matrix (Fin n) (Fin p) ℝ} {Xr : Matrix (Fin n) (Fin r) ℝ}
variable {y : Fin n → Ω → ℝ} {βp : Fin p → ℝ} {βr : Fin r → ℝ} {σ2 : ℝ}

/-- 以真值 `σ²` 计算的 `C_p` 的期望：`E[Γ_p] = p + β_r′X_r′M_pX_rβ_r / σ²`。 -/
theorem E_gammaP (M : SubsetModel μ Xp Xr y βp βr σ2) (hX : IsUnit (Xpᵀ * Xp).det)
    (hσ : σ2 ≠ 0) :
    ∫ ω, gammaP Xp (fun i => y i ω) σ2 ∂μ = (p : ℝ) + biasSS Xp Xr βr / σ2 := by
  have hsum : SSERV Xp y = fun ω => ∑ i, (residMatRV Xp y i ω) ^ 2 := by
    funext ω
    simp only [SSERV, SSE_eq_sum_sq, residMatRV_apply]
  have hint : Integrable (fun ω => SSERV Xp y ω / σ2) μ := by
    have h1 : Integrable (fun ω => ∑ i, (residMatRV Xp y i ω) ^ 2) μ :=
      integrable_finsetSum Finset.univ fun i _ => (memLp_linComb _ y M.memLp).integrable_sq
    have h2 : Integrable (fun ω => (∑ i, (residMatRV Xp y i ω) ^ 2) / σ2) μ := h1.div_const σ2
    have hfun : (fun ω => (∑ i, (residMatRV Xp y i ω) ^ 2) / σ2)
        = fun ω => SSERV Xp y ω / σ2 := by
      funext ω
      rw [hsum]
    rwa [hfun] at h2
  change ∫ ω, (((fun ω : Ω => SSERV Xp y ω / σ2) - (fun _ : Ω => (n : ℝ)))
      + (fun _ : Ω => 2 * (p : ℝ))) ω ∂μ = (p : ℝ) + biasSS Xp Xr βr / σ2
  rw [integral_add' (hint.sub (integrable_const _)) (integrable_const _),
    integral_sub' hint (integrable_const _), integral_div, E_SSE_sub M hX]
  simp
  field_simp
  ring

end GammaP

/-! ### AIC 与 BIC -/

/-- 在极大似然 `σ̂² = SS_Res / n` 处：`-2ℓ(σ̂²) = n ln(2π) + n ln(SS_Res/n) + n`。 -/
theorem neg_two_normalLogLik_mle (n : ℕ) (hn : (n : ℝ) ≠ 0) (ssRes : ℝ) (hS : ssRes ≠ 0) :
    -2 * normalLogLik n ssRes (ssRes / (n : ℝ))
      = (n : ℝ) * Real.log (2 * Real.pi) + (n : ℝ) * Real.log (ssRes / (n : ℝ)) + (n : ℝ) := by
  have hσ : ssRes / (n : ℝ) ≠ 0 := div_ne_zero hS hn
  have hdiv : ssRes / (2 * (ssRes / (n : ℝ))) = (n : ℝ) / 2 := by
    field_simp
  simp only [normalLogLik, hdiv]
  ring

/-- OLS 形式的 AIC 与 `-2ℓ(σ̂²) + 2p` 只差与模型无关的常数 `n ln(2π) + n`。 -/
theorem aic_eq_neg_two_logLik (n : ℕ) (hn : (n : ℝ) ≠ 0) (ssRes : ℝ) (hS : ssRes ≠ 0)
    (p : ℕ) :
    aic n ssRes p = -2 * normalLogLik n ssRes (ssRes / (n : ℝ)) + 2 * (p : ℝ)
      - ((n : ℝ) * Real.log (2 * Real.pi) + (n : ℝ)) := by
  rw [neg_two_normalLogLik_mle n hn ssRes hS]
  simp only [aic]
  ring

/-- OLS 形式的 BIC 与 `-2ℓ(σ̂²) + p ln n` 只差与模型无关的常数 `n ln(2π) + n`。 -/
theorem bic_eq_neg_two_logLik (n : ℕ) (hn : (n : ℝ) ≠ 0) (ssRes : ℝ) (hS : ssRes ≠ 0)
    (p : ℕ) :
    bic n ssRes p = -2 * normalLogLik n ssRes (ssRes / (n : ℝ)) + (p : ℝ) * Real.log (n : ℝ)
      - ((n : ℝ) * Real.log (2 * Real.pi) + (n : ℝ)) := by
  rw [neg_two_normalLogLik_mle n hn ssRes hS]
  simp only [bic]
  ring

/-- BIC 与 AIC 之差：`BIC - AIC = p(ln n - 2)`。 -/
theorem bic_eq_aic (n : ℕ) (ssRes : ℝ) (p : ℕ) :
    bic n ssRes p = aic n ssRes p + (p : ℝ) * (Real.log (n : ℝ) - 2) := by
  simp only [bic, aic]
  ring

/-- 同一 `SS_Res` 下参数更多则 AIC 更大：信息准则惩罚模型复杂度。 -/
theorem aic_lt_aic (n : ℕ) (ssRes : ℝ) {p q : ℕ} (hpq : p < q) :
    aic n ssRes p < aic n ssRes q := by
  simp only [aic]
  have h : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  linarith

/-- `n > 1` 时，同一 `SS_Res` 下参数更多则 BIC 更大。 -/
theorem bic_lt_bic (n : ℕ) (ssRes : ℝ) (hn : 1 < n) {p q : ℕ} (hpq : p < q) :
    bic n ssRes p < bic n ssRes q := by
  simp only [bic]
  have h : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  have hlog : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast hn
  nlinarith

end Mat314
