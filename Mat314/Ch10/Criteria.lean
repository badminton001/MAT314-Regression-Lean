import Mat314.Ch04.Press
import Mat314.Ch10.Subset

/-!
# 子模型选择准则

子模型的判定系数 `R²_p`、调整判定系数 `R²_Adj,p`、残差均方 `MS_Res`、Mallows `C_p`，
以及正态误差对数似然与 OLS 形式的 AIC、BIC 准则。
-/

namespace Mat314

open Matrix
open scoped Matrix

/-! ### 定义 -/

section Definitions

variable {n p q : ℕ}

/-- 子模型的残差平方和：`SS_Res`。 -/
noncomputable abbrev SSResSub (Xp : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  SSE Xp y (betaHat Xp y)

/-- 子模型的残差均方：`MS_Res = SS_Res / (n - p)`。 -/
noncomputable def msResSub (Xp : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  SSResSub Xp y / ((n : ℝ) - (p : ℝ))

/-- 子模型的判定系数：`R²_p = 1 - SS_Res / SS_T`。 -/
noncomputable abbrev R2sub (Xp : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (ssT : ℝ) : ℝ :=
  R2fit Xp y ssT

/-- 调整判定系数：`R²_Adj,p = 1 - ((n - 1) / (n - p))(1 - R²_p)`。 -/
noncomputable def adjR2 (Xp : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (ssT : ℝ) : ℝ :=
  1 - ((n : ℝ) - 1) / ((n : ℝ) - (p : ℝ)) * (1 - R2sub Xp y ssT)

/-- Mallows `C_p` 统计量：`C_p = SS_Res / MS_Res(全模型) - n + 2p`。 -/
noncomputable def mallowsCp (Xp : Matrix (Fin n) (Fin p) ℝ) (Xf : Matrix (Fin n) (Fin q) ℝ)
    (y : Fin n → ℝ) : ℝ :=
  SSResSub Xp y / msResSub Xf y - (n : ℝ) + 2 * (p : ℝ)

/-- 以真值 `σ²` 替代全模型残差均方时的 `C_p`：`Γ_p = SS_Res / σ² - n + 2p`。 -/
noncomputable def gammaP (Xp : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (σ2 : ℝ) : ℝ :=
  SSResSub Xp y / σ2 - (n : ℝ) + 2 * (p : ℝ)

/-- 正态误差模型的对数似然：`ℓ(σ²) = -(n / 2) ln(2π) - (n / 2) ln σ² - SS_Res / (2σ²)`。 -/
noncomputable def normalLogLik (n : ℕ) (ssRes σ2 : ℝ) : ℝ :=
  -((n : ℝ) / 2) * Real.log (2 * Real.pi) - ((n : ℝ) / 2) * Real.log σ2 - ssRes / (2 * σ2)

/-- AIC 的 OLS 形式：`AIC = n ln(SS_Res / n) + 2p`。 -/
noncomputable def aic (n : ℕ) (ssRes : ℝ) (p : ℕ) : ℝ :=
  (n : ℝ) * Real.log (ssRes / (n : ℝ)) + 2 * (p : ℝ)

/-- BIC 的 OLS 形式：`BIC = n ln(SS_Res / n) + p ln n`。 -/
noncomputable def bic (n : ℕ) (ssRes : ℝ) (p : ℕ) : ℝ :=
  (n : ℝ) * Real.log (ssRes / (n : ℝ)) + (p : ℝ) * Real.log (n : ℝ)

end Definitions

/-! ### 判定系数、残差均方与子模型计数 -/

section R2Criteria

variable {n p q : ℕ}

/-- 调整判定系数的等价形式：`1 - R²_Adj,p = (n - 1)MS_Res / SS_T`。 -/
theorem one_sub_adjR2 (Xp : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (ssT : ℝ)
    (hnp : (n : ℝ) - (p : ℝ) ≠ 0) (hT : ssT ≠ 0) :
    1 - adjR2 Xp y ssT = ((n : ℝ) - 1) * msResSub Xp y / ssT := by
  simp only [adjR2, R2sub, R2fit, msResSub, SSResSub]
  field_simp
  ring

/-- 调整 `R²` 与 `MS_Res` 准则等价：`R²_Adj,p ≤ R²_Adj,q ↔ MS_Res,q ≤ MS_Res,p`。 -/
theorem adjR2_le_iff_msResSub_ge (Xp : Matrix (Fin n) (Fin p) ℝ)
    (Xq : Matrix (Fin n) (Fin q) ℝ) (y : Fin n → ℝ) (ssT : ℝ)
    (hnp : (n : ℝ) - (p : ℝ) ≠ 0) (hnq : (n : ℝ) - (q : ℝ) ≠ 0) (hT : 0 < ssT) (hn : 1 < n) :
    adjR2 Xp y ssT ≤ adjR2 Xq y ssT ↔ msResSub Xq y ≤ msResSub Xp y := by
  have h1 := one_sub_adjR2 Xp y ssT hnp (ne_of_gt hT)
  have h2 := one_sub_adjR2 Xq y ssT hnq (ne_of_gt hT)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hiff : 1 - adjR2 Xq y ssT ≤ 1 - adjR2 Xp y ssT ↔ msResSub Xq y ≤ msResSub Xp y := by
    rw [h1, h2, div_le_div_iff_of_pos_right hT, mul_le_mul_iff_right₀ hn1]
  rw [← hiff]
  constructor <;> intro h <;> linarith

/-- 调整判定系数不超过判定系数：`R²_Adj,p ≤ R²_p`。 -/
theorem adjR2_le_R2 (Xp : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (ssT : ℝ)
    (hp : 1 ≤ p) (hpn : p < n) (hT : 0 < ssT) :
    adjR2 Xp y ssT ≤ R2sub Xp y ssT := by
  have hpn' : (p : ℝ) < (n : ℝ) := by exact_mod_cast hpn
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hnp : (n : ℝ) - (p : ℝ) ≠ 0 := by linarith
  have hSS : 0 ≤ SSResSub Xp y := by
    rw [SSResSub, SSE_eq_sum_sq]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hdiff : (1 - adjR2 Xp y ssT) - (1 - R2sub Xp y ssT)
      = ((p : ℝ) - 1) * SSResSub Xp y / (((n : ℝ) - (p : ℝ)) * ssT) := by
    rw [one_sub_adjR2 Xp y ssT hnp (ne_of_gt hT), msResSub, R2sub, R2fit, SSResSub]
    field_simp
    ring
  have hnonneg : 0 ≤ (1 - adjR2 Xp y ssT) - (1 - R2sub Xp y ssT) := by
    rw [hdiff]
    exact div_nonneg (mul_nonneg hp1 hSS) (le_of_lt (mul_pos (by linarith) hT))
  linarith

/-- 从 `k` 个候选回归量中选取 `m` 个的子模型总数：`C(k, m)`。 -/
theorem card_submodels (k m : ℕ) :
    (Finset.powersetCard m (Finset.univ : Finset (Fin k))).card = Nat.choose k m := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end R2Criteria

/-! ### Mallows `C_p` -/

section MallowsCp

variable {n p q r : ℕ}

/-- 无偏时 `C_p = p`。 -/
theorem mallowsCp_eq_of_bias_zero (Xp : Matrix (Fin n) (Fin p) ℝ)
    (Xf : Matrix (Fin n) (Fin q) ℝ) (y : Fin n → ℝ)
    (h : SSResSub Xp y = ((n : ℝ) - (p : ℝ)) * msResSub Xf y) (h0 : msResSub Xf y ≠ 0) :
    mallowsCp Xp Xf y = (p : ℝ) := by
  simp only [mallowsCp, h]
  field_simp
  ring

/-- 以 `σ²` 替代全模型残差均方时，`C_p = Γ_p`。 -/
lemma mallowsCp_eq_gammaP (Xp : Matrix (Fin n) (Fin p) ℝ) (Xf : Matrix (Fin n) (Fin q) ℝ)
    (y : Fin n → ℝ) (σ2 : ℝ) (h : msResSub Xf y = σ2) :
    mallowsCp Xp Xf y = gammaP Xp y σ2 := by
  simp only [mallowsCp, gammaP, h]

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Xp : Matrix (Fin n) (Fin p) ℝ} {Xr : Matrix (Fin n) (Fin r) ℝ}
variable {y : Fin n → Ω → ℝ} {βp : Fin p → ℝ} {βr : Fin r → ℝ} {σ2 : ℝ}

/-- `E[Γ_p] = p + β_r′X_r′M_pX_rβ_r / σ²`。 -/
theorem E_gammaP (M : SubsetModel μ Xp Xr y βp βr σ2) (hX : IsUnit (Xpᵀ * Xp).det)
    (hσ : σ2 ≠ 0) :
    ∫ ω, gammaP Xp (fun i => y i ω) σ2 ∂μ = (p : ℝ) + biasSS Xp Xr βr / σ2 := by
  have hint : Integrable (fun ω => SSERV Xp y ω / σ2) μ := by
    have hsum : SSERV Xp y = fun ω => ∑ i, (residMatRV Xp y i ω) ^ 2 := by
      funext ω
      simp only [SSERV, SSE_eq_sum_sq, residMatRV_apply]
    rw [hsum]
    exact (integrable_finsetSum Finset.univ
      fun i _ => (memLp_linComb _ y M.memLp).integrable_sq).div_const σ2
  change ∫ ω, (((fun ω : Ω => SSERV Xp y ω / σ2) - (fun _ : Ω => (n : ℝ)))
      + (fun _ : Ω => 2 * (p : ℝ))) ω ∂μ = (p : ℝ) + biasSS Xp Xr βr / σ2
  rw [integral_add' (hint.sub (integrable_const _)) (integrable_const _),
    integral_sub' hint (integrable_const _), integral_div, E_SSE_sub M hX]
  simp
  field_simp
  ring

end MallowsCp

/-! ### AIC 与 BIC -/

/-- 在极大似然估计 `σ̂² = SS_Res / n` 处：`-2ℓ(σ̂²) = n ln(2π) + n ln(SS_Res / n) + n`。 -/
theorem neg_two_normalLogLik_mle (n : ℕ) (hn : (n : ℝ) ≠ 0) (ssRes : ℝ) (hS : ssRes ≠ 0) :
    -2 * normalLogLik n ssRes (ssRes / (n : ℝ))
      = (n : ℝ) * Real.log (2 * Real.pi) + (n : ℝ) * Real.log (ssRes / (n : ℝ)) + (n : ℝ) := by
  have hdiv : ssRes / (2 * (ssRes / (n : ℝ))) = (n : ℝ) / 2 := by field_simp
  simp only [normalLogLik, hdiv]
  ring

/-- AIC 与 `-2ℓ(σ̂²) + 2p` 相差与模型无关的常数 `n ln(2π) + n`。 -/
theorem aic_eq_neg_two_logLik (n : ℕ) (hn : (n : ℝ) ≠ 0) (ssRes : ℝ) (hS : ssRes ≠ 0) (p : ℕ) :
    aic n ssRes p = -2 * normalLogLik n ssRes (ssRes / (n : ℝ)) + 2 * (p : ℝ)
      - ((n : ℝ) * Real.log (2 * Real.pi) + (n : ℝ)) := by
  rw [neg_two_normalLogLik_mle n hn ssRes hS]
  simp only [aic]
  ring

/-- BIC 与 `-2ℓ(σ̂²) + p ln n` 相差与模型无关的常数 `n ln(2π) + n`。 -/
theorem bic_eq_neg_two_logLik (n : ℕ) (hn : (n : ℝ) ≠ 0) (ssRes : ℝ) (hS : ssRes ≠ 0) (p : ℕ) :
    bic n ssRes p = -2 * normalLogLik n ssRes (ssRes / (n : ℝ)) + (p : ℝ) * Real.log (n : ℝ)
      - ((n : ℝ) * Real.log (2 * Real.pi) + (n : ℝ)) := by
  rw [neg_two_normalLogLik_mle n hn ssRes hS]
  simp only [bic]
  ring

/-- BIC 与 AIC 的关系：`BIC = AIC + p(ln n - 2)`。 -/
theorem bic_eq_aic (n : ℕ) (ssRes : ℝ) (p : ℕ) :
    bic n ssRes p = aic n ssRes p + (p : ℝ) * (Real.log (n : ℝ) - 2) := by
  simp only [bic, aic]
  ring

/-- 同一 `SS_Res` 下参数越多，AIC 越大。 -/
theorem aic_lt_aic (n : ℕ) (ssRes : ℝ) {p q : ℕ} (hpq : p < q) :
    aic n ssRes p < aic n ssRes q := by
  simp only [aic]
  have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  linarith

/-- `n > 1` 且同一 `SS_Res` 下参数越多，BIC 越大。 -/
theorem bic_lt_bic (n : ℕ) (ssRes : ℝ) (hn : 1 < n) {p q : ℕ} (hpq : p < q) :
    bic n ssRes p < bic n ssRes q := by
  simp only [bic]
  have hpq' : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  nlinarith

end Mat314
