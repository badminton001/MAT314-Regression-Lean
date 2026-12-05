import Mat314.Ch04.Residuals

/-!
# 杠杆值与 PRESS 统计量

杠杆值 `hᵢᵢ` 的取值范围 `0 ≤ hᵢᵢ ≤ 1`，PRESS 残差 `e₍ᵢ₎ = eᵢ / (1 - hᵢᵢ)` 的方差与标准化形式，
以及 `SS_Res ≤ PRESS`、`R²_pred ≤ R²`。
-/

namespace Mat314

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

/-! ### 杠杆值的取值范围 -/

section Leverage

variable {n p : ℕ}

/-- `H` 的元素关于下标对称：`hᵢⱼ = hⱼᵢ`。 -/
lemma hatMat_apply_comm (X : Matrix (Fin n) (Fin p) ℝ) (i j : Fin n) :
    hatMat X i j = hatMat X j i := by
  conv_lhs => rw [← hatMat_transpose X]
  rw [Matrix.transpose_apply]

/-- `hᵢᵢ = ∑ₖ hᵢₖ²`。 -/
theorem hatMat_diag_eq_sum_sq (X : Matrix (Fin n) (Fin p) ℝ) (hX : IsUnit (Xᵀ * X).det)
    (i : Fin n) :
    hatMat X i i = ∑ k, (hatMat X i k) ^ 2 := by
  have h : hatMat X i i = (hatMat X * hatMat X) i i := by rw [hatMat_mul_self X hX]
  rw [h, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hatMat_apply_comm X k i, sq]

/-- 杠杆值非负：`0 ≤ hᵢᵢ`。 -/
theorem hatMat_diag_nonneg (X : Matrix (Fin n) (Fin p) ℝ) (hX : IsUnit (Xᵀ * X).det) (i : Fin n) :
    0 ≤ hatMat X i i := by
  rw [hatMat_diag_eq_sum_sq X hX i]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

/-- 杠杆值不超过 `1`：`hᵢᵢ ≤ 1`。 -/
theorem hatMat_diag_le_one (X : Matrix (Fin n) (Fin p) ℝ) (hX : IsUnit (Xᵀ * X).det) (i : Fin n) :
    hatMat X i i ≤ 1 := by
  have hsq := hatMat_diag_eq_sum_sq X hX i
  have hle : (hatMat X i i) ^ 2 ≤ ∑ k, (hatMat X i k) ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (hatMat X i k)) (Finset.mem_univ i)
  rw [← hsq] at hle
  have h0 : 0 ≤ hatMat X i i := hatMat_diag_nonneg X hX i
  nlinarith

end Leverage

/-! ### PRESS 残差与统计量 -/

section PressDefs

variable {n p : ℕ} {Ω : Type*}

/-- PRESS 残差：`e₍ᵢ₎ = eᵢ / (1 - hᵢᵢ)`。 -/
noncomputable def pressResid (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  residVec X y i / (1 - hatMat X i i)

/-- PRESS 统计量：`PRESS = ∑ᵢ e₍ᵢ₎²`。 -/
noncomputable def PRESS (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, (pressResid X y i) ^ 2

/-- 预测判定系数：`R²_pred = 1 - PRESS / SS_T`。 -/
noncomputable def R2pred (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (ssT : ℝ) : ℝ :=
  1 - PRESS X y / ssT

/-- 拟合判定系数：`R² = 1 - SS_Res / SS_T`。 -/
noncomputable def R2fit (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (ssT : ℝ) : ℝ :=
  1 - SSE X y (betaHat X y) / ssT

/-- PRESS 残差的随机变量形式。 -/
noncomputable def pressResidRV (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → Ω → ℝ)
    (i : Fin n) : Ω → ℝ :=
  fun ω => residMatRV X y i ω / (1 - hatMat X i i)

/-- PRESS 残差的随机变量形式逐点等于样本 PRESS 残差。 -/
lemma pressResidRV_apply (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → Ω → ℝ)
    (i : Fin n) (ω : Ω) :
    pressResidRV X y i ω = pressResid X (fun k => y k ω) i := by
  simp only [pressResidRV, pressResid, residMatRV_apply]

end PressDefs

section PressProperties

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → Ω → ℝ} {β : Fin p → ℝ} {σ2 : ℝ}

/-- `Var[e₍ᵢ₎] = σ² / (1 - hᵢᵢ)`。 -/
theorem Var_pressResid (M : MLRModel μ X y β σ2) (hX : IsUnit (Xᵀ * X).det) (i : Fin n)
    (hii : hatMat X i i ≠ 1) :
    variance (pressResidRV X y i) μ = σ2 / (1 - hatMat X i i) := by
  have hd : 1 - hatMat X i i ≠ 0 := sub_ne_zero.mpr (Ne.symm hii)
  have hfun : pressResidRV X y i = fun ω => (1 - hatMat X i i)⁻¹ * residMatRV X y i ω := by
    funext ω
    simp only [pressResidRV, div_eq_mul_inv, mul_comm]
  rw [hfun, variance_const_mul, Var_resid M hX i]
  field_simp

/-- 标准化 PRESS 残差的平方：`e₍ᵢ₎² / Var[e₍ᵢ₎] = eᵢ² / (σ²(1 - hᵢᵢ))`。 -/
theorem pressResid_std_sq (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (σ2 : ℝ)
    (i : Fin n) (hii : hatMat X i i ≠ 1) (hσ : σ2 ≠ 0) :
    (pressResid X y i) ^ 2 / (σ2 / (1 - hatMat X i i))
      = (residVec X y i) ^ 2 / (σ2 * (1 - hatMat X i i)) := by
  have hd : 1 - hatMat X i i ≠ 0 := sub_ne_zero.mpr (Ne.symm hii)
  simp only [pressResid, div_pow]
  field_simp

/-- `SS_Res ≤ PRESS`。 -/
theorem SSRes_le_PRESS (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (hX : IsUnit (Xᵀ * X).det) (hne : ∀ i, hatMat X i i ≠ 1) :
    SSE X y (betaHat X y) ≤ PRESS X y := by
  rw [SSE_eq_sum_sq, PRESS]
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 : 0 ≤ hatMat X i i := hatMat_diag_nonneg X hX i
  have hlt : hatMat X i i < 1 := lt_of_le_of_ne (hatMat_diag_le_one X hX i) (hne i)
  have hd : 0 < 1 - hatMat X i i := by linarith
  have hsq : (1 - hatMat X i i) ^ 2 ≤ 1 := by nlinarith
  simp only [pressResid, div_pow]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 - hatMat X i i) ^ 2)]
  nlinarith [sq_nonneg (residVec X y i)]

/-- 预测判定系数不超过拟合判定系数：`R²_pred ≤ R²`。 -/
theorem R2pred_le_R2fit (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (ssT : ℝ)
    (hX : IsUnit (Xᵀ * X).det) (hne : ∀ i, hatMat X i i ≠ 1) (hssT : 0 < ssT) :
    R2pred X y ssT ≤ R2fit X y ssT := by
  have hdiv : SSE X y (betaHat X y) / ssT ≤ PRESS X y / ssT :=
    div_le_div_of_nonneg_right (SSRes_le_PRESS X y hX hne) (le_of_lt hssT)
  simp only [R2pred, R2fit]
  linarith

end PressProperties

end Mat314
