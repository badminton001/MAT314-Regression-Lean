/-
# PRESS 统计量

PRESS 残差 `e₍ᵢ₎ = eᵢ/(1 - hᵢᵢ)` 用一次最小二乘拟合就能算出去掉第 `i` 个观测后的预测误差。
本章给出它的方差、标准化形式，以及 `PRESS ≥ SS_Res`——后者说明 PRESS 比残差平方和更严格。
-/
import Mat314.Ch04.Residuals

namespace Mat314

open Finset MeasureTheory ProbabilityTheory
open Matrix
open scoped Matrix

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ### 杠杆值的取值范围 -/

/-- `H` 的元素关于下标对称。 -/
lemma hatMat_apply_comm (X : Matrix (Fin n) (Fin p) ℝ) (i j : Fin n) :
    hatMat X i j = hatMat X j i := by
  conv_lhs => rw [← hatMat_transpose X]
  rw [Matrix.transpose_apply]

/-- 幂等性给出 `hᵢᵢ = ∑ₖ hᵢₖ²`。 -/
lemma hatMat_diag_eq_sum_sq (X : Matrix (Fin n) (Fin p) ℝ) (hX : IsUnit (Xᵀ * X).det)
    (i : Fin n) :
    hatMat X i i = ∑ k, (hatMat X i k) ^ 2 := by
  have h : hatMat X i i = (hatMat X * hatMat X) i i := by rw [hatMat_mul_self X hX]
  rw [h, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hatMat_apply_comm X k i]
  ring

/-- 杠杆值非负。 -/
lemma hatMat_diag_nonneg (X : Matrix (Fin n) (Fin p) ℝ) (hX : IsUnit (Xᵀ * X).det)
    (i : Fin n) :
    0 ≤ hatMat X i i := by
  rw [hatMat_diag_eq_sum_sq X hX i]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

/-- 杠杆值不超过 `1`。 -/
lemma hatMat_diag_le_one (X : Matrix (Fin n) (Fin p) ℝ) (hX : IsUnit (Xᵀ * X).det)
    (i : Fin n) :
    hatMat X i i ≤ 1 := by
  have hsq := hatMat_diag_eq_sum_sq X hX i
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (hatMat X i k) ^ 2 :=
    fun k _ => sq_nonneg _
  have hle : (hatMat X i i) ^ 2 ≤ ∑ k, (hatMat X i k) ^ 2 :=
    Finset.single_le_sum hnn (Finset.mem_univ i)
  rw [← hsq] at hle
  have h0 : 0 ≤ hatMat X i i := hatMat_diag_nonneg X hX i
  nlinarith

/-! ### PRESS 残差与统计量 -/

/-- PRESS 残差 `e₍ᵢ₎ = eᵢ/(1 - hᵢᵢ)`：去掉第 `i` 个观测后的预测误差。 -/
noncomputable def pressResid (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  residVec X y i / (1 - hatMat X i i)

/-- PRESS 统计量 `∑ᵢ e₍ᵢ₎²`。 -/
noncomputable def PRESS (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, (pressResid X y i) ^ 2

/-- 基于 PRESS 的预测 `R²`。 -/
noncomputable def R2pred (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (ssT : ℝ) : ℝ :=
  1 - PRESS X y / ssT

/-- 拟合 `R² = 1 - SS_Res/SS_T`。 -/
noncomputable def R2fit (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (ssT : ℝ) : ℝ :=
  1 - SSE X y (betaHat X y) / ssT

/-- PRESS 残差的随机变量形式。 -/
noncomputable def pressResidRV (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → Ω → ℝ)
    (i : Fin n) : Ω → ℝ :=
  fun ω => residMatRV X y i ω / (1 - hatMat X i i)

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- 逐点等于样本 PRESS 残差。 -/
lemma pressResidRV_apply (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → Ω → ℝ)
    (i : Fin n) (ω : Ω) :
    pressResidRV X y i ω = pressResid X (fun k => y k ω) i := by
  simp only [pressResidRV, pressResid, residMatRV_apply]

/-- `Var[e₍ᵢ₎] = σ²/(1 - hᵢᵢ)`。 -/
theorem Var_pressResid (M : MLRModel μ X y β σ2) (hX : IsUnit (Xᵀ * X).det) (i : Fin n)
    (hii : hatMat X i i ≠ 1) :
    variance (pressResidRV X y i) μ = σ2 / (1 - hatMat X i i) := by
  have hd : (1 - hatMat X i i) ≠ 0 := sub_ne_zero.mpr (Ne.symm hii)
  have hfun : pressResidRV X y i
      = fun ω => (1 - hatMat X i i)⁻¹ * residMatRV X y i ω := by
    funext ω
    simp only [pressResidRV, div_eq_mul_inv, mul_comm]
  rw [hfun, variance_const_mul, Var_resid M hX i]
  field_simp

/-- 标准化 PRESS 残差的平方：`e₍ᵢ₎²/Var[e₍ᵢ₎] = eᵢ²/(σ²(1 - hᵢᵢ))`。 -/
theorem pressResid_std_sq (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (σ2 : ℝ)
    (i : Fin n) (hii : hatMat X i i ≠ 1) (hσ : σ2 ≠ 0) :
    (pressResid X y i) ^ 2 / (σ2 / (1 - hatMat X i i))
      = (residVec X y i) ^ 2 / (σ2 * (1 - hatMat X i i)) := by
  have hd : (1 - hatMat X i i) ≠ 0 := sub_ne_zero.mpr (Ne.symm hii)
  simp only [pressResid, div_pow]
  field_simp

/-- `SS_Res ≤ PRESS`：放大的残差只会让平方和更大。 -/
theorem SSRes_le_PRESS (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (hX : IsUnit (Xᵀ * X).det) (hne : ∀ i, hatMat X i i ≠ 1) :
    SSE X y (betaHat X y) ≤ PRESS X y := by
  rw [SSE_eq_sum_sq, PRESS]
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 : 0 ≤ hatMat X i i := hatMat_diag_nonneg X hX i
  have h1 : hatMat X i i ≤ 1 := hatMat_diag_le_one X hX i
  have hlt : hatMat X i i < 1 := lt_of_le_of_ne h1 (hne i)
  have hd : 0 < 1 - hatMat X i i := by linarith
  have hsq : (1 - hatMat X i i) ^ 2 ≤ 1 := by nlinarith
  simp only [pressResid, div_pow]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 - hatMat X i i) ^ 2)]
  nlinarith [sq_nonneg (residVec X y i), sq_nonneg (1 - hatMat X i i)]

/-- 预测 `R²` 不超过拟合 `R²`。 -/
theorem R2pred_le_R2fit (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (ssT : ℝ)
    (hX : IsUnit (Xᵀ * X).det) (hne : ∀ i, hatMat X i i ≠ 1) (hssT : 0 < ssT) :
    R2pred X y ssT ≤ R2fit X y ssT := by
  have h := SSRes_le_PRESS X y hX hne
  have hdiv : SSE X y (betaHat X y) / ssT ≤ PRESS X y / ssT :=
    div_le_div_of_nonneg_right h (le_of_lt hssT)
  simp only [R2pred, R2fit]
  linarith

end Mat314
