import Mat314.Ch04.Residuals

/-!
# 模型验证：新数据上的预测误差

新观测上的平均预测误差、平均平方预测误差与新数据判定系数 `R²_prediction`；
给出它们的期望、方差，以及新数据期望平方预测误差不低于估计样本 `E[MS_Res] = σ²` 的结论。
-/

namespace Mat314

/-! ### 预测误差统计量 -/

section Statistics

variable {m : ℕ}

/-- 平均预测误差：`(1 / m)∑ᵢ (yᵢ - ŷᵢ)`。 -/
noncomputable def avgPredErr (yhat y : Fin m → ℝ) : ℝ :=
  (∑ i, (y i - yhat i)) / (m : ℝ)

/-- 平均平方预测误差：`(1 / m)∑ᵢ (yᵢ - ŷᵢ)²`。 -/
noncomputable def avgSqPredErr (yhat y : Fin m → ℝ) : ℝ :=
  (∑ i, (y i - yhat i) ^ 2) / (m : ℝ)

/-- 新数据判定系数：`R²_prediction = 1 - ∑ᵢ (yᵢ - ŷᵢ)² / SS_T`。 -/
noncomputable def R2prediction (yhat y : Fin m → ℝ) : ℝ :=
  1 - (∑ i, (y i - yhat i) ^ 2) / SST y

/-- 新数据判定系数不超过 `1`：`R²_prediction ≤ 1`。 -/
theorem R2prediction_le_one (yhat y : Fin m → ℝ) : R2prediction yhat y ≤ 1 := by
  have hSST : 0 ≤ SST y := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSSE : 0 ≤ ∑ i, (y i - yhat i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [R2prediction]
  linarith [div_nonneg hSSE hSST]

/-- 新数据判定系数与平均平方预测误差的关系：`R²_prediction = 1 - m·MSE_pred / SS_T`。 -/
theorem R2prediction_eq_avgSqPredErr (yhat y : Fin m → ℝ) (hm : (m : ℝ) ≠ 0) :
    R2prediction yhat y = 1 - (m : ℝ) * avgSqPredErr yhat y / SST y := by
  have h : (m : ℝ) * ((∑ i, (y i - yhat i) ^ 2) / (m : ℝ)) = ∑ i, (y i - yhat i) ^ 2 := by
    field_simp
  rw [R2prediction, avgSqPredErr, h]

end Statistics

/-! ### 新数据模型 -/

section NewData

open MeasureTheory ProbabilityTheory
open scoped Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : ℕ} {y : Fin m → Ω → ℝ} {mean : Fin m → ℝ} {σ2 : ℝ}

/-- 新观测的分布模型：二阶矩有限、均值 `mean`、同方差 `σ²`、观测两两独立。 -/
structure PredDataModel (μ : Measure Ω) (y : Fin m → Ω → ℝ) (mean : Fin m → ℝ) (σ2 : ℝ) : Prop where
  memLp : ∀ i, MemLp (y i) 2 μ
  mean : ∀ i, ∫ ω, y i ω ∂μ = mean i
  varm : ∀ i, variance (y i) μ = σ2
  indep : Pairwise fun i j => IndepFun (y i) (y j) μ

/-- 随机变量平方偏差的期望：`E[(Y - c)²] = Var[Y] + (E[Y] - c)²`。 -/
lemma integral_sq_sub_const {Y : Ω → ℝ} (hY : MemLp Y 2 μ) (c : ℝ) :
    ∫ ω, (Y ω - c) ^ 2 ∂μ = variance Y μ + (∫ ω, Y ω ∂μ - c) ^ 2 := by
  have h := variance_eq_sub (hY.sub (memLp_const c))
  change variance (Y - fun _ => c) μ
      = ∫ ω, (Y ω - c) ^ 2 ∂μ - (∫ ω, (Y ω - c) ∂μ) ^ 2 at h
  have hvar : variance (Y - fun _ => c) μ = variance Y μ := by
    have hfun : (Y - fun _ => c) = fun ω => Y ω + (-c) := funext fun ω => sub_eq_add_neg _ _
    rw [hfun, variance_add_const hY.aestronglyMeasurable (-c)]
  have hint : ∫ ω, (Y ω - c) ∂μ = (∫ ω, Y ω ∂μ) - c := by
    rw [integral_sub (hY.integrable (by norm_num)) (integrable_const _), integral_const]
    simp
  rw [hvar, hint] at h
  linarith

/-- 平均预测误差的期望：`E[(1 / m)∑ᵢ (yᵢ - ŷᵢ)] = (∑ᵢ μᵢ - ∑ᵢ ŷᵢ) / m`。 -/
theorem E_avgPredErr (N : PredDataModel μ y mean σ2) (yhat : Fin m → ℝ) :
    ∫ ω, avgPredErr yhat (fun i => y i ω) ∂μ = (∑ i, mean i - ∑ i, yhat i) / (m : ℝ) := by
  simp only [avgPredErr]
  rw [integral_div, integral_finsetSum]
  · have hterm : ∀ i, ∫ ω, (y i ω - yhat i) ∂μ = mean i - yhat i := fun i => by
      rw [integral_sub ((N.memLp i).integrable (by norm_num)) (integrable_const _),
        integral_const, N.mean i]
      simp
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
  · intro i _
    exact ((N.memLp i).integrable (by norm_num)).sub (integrable_const _)

/-- 预测无偏（`ŷ = μ`）时，平均预测误差的期望为零。 -/
theorem E_avgPredErr_eq_zero (N : PredDataModel μ y mean σ2) :
    ∫ ω, avgPredErr mean (fun i => y i ω) ∂μ = 0 := by
  rw [E_avgPredErr N mean, sub_self, zero_div]

/-- 平均预测误差的期望为零：`E[(1 / m)∑ᵢ (yᵢ - ŷᵢ)] = 0 ↔ ∑ᵢ μᵢ = ∑ᵢ ŷᵢ`。 -/
theorem E_avgPredErr_eq_zero_iff (N : PredDataModel μ y mean σ2) (yhat : Fin m → ℝ)
    (hm : (m : ℝ) ≠ 0) :
    (∫ ω, avgPredErr yhat (fun i => y i ω) ∂μ = 0) ↔ (∑ i, mean i = ∑ i, yhat i) := by
  rw [E_avgPredErr N yhat, div_eq_zero_iff, or_iff_left hm, sub_eq_zero]

/-- 平均平方预测误差的期望：`E[MSE_pred] = σ² + (1 / m)∑ᵢ (μᵢ - ŷᵢ)²`。 -/
theorem E_avgSqPredErr (N : PredDataModel μ y mean σ2) (yhat : Fin m → ℝ) (hm : (m : ℝ) ≠ 0) :
    ∫ ω, avgSqPredErr yhat (fun i => y i ω) ∂μ
      = σ2 + (∑ i, (mean i - yhat i) ^ 2) / (m : ℝ) := by
  simp only [avgSqPredErr]
  rw [integral_div, integral_finsetSum]
  · have hterm : ∀ i, ∫ ω, (y i ω - yhat i) ^ 2 ∂μ = σ2 + (mean i - yhat i) ^ 2 := fun i => by
      have h := integral_sq_sub_const (N.memLp i) (yhat i)
      rwa [N.mean i, N.varm i] at h
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, sum_const_real]
    field_simp
  · intro i _
    exact ((N.memLp i).sub (memLp_const (yhat i))).integrable_sq

/-- 新数据平均平方预测误差的期望不低于 `σ²`：`σ² ≤ E[MSE_pred]`。 -/
theorem le_E_avgSqPredErr (N : PredDataModel μ y mean σ2) (yhat : Fin m → ℝ) (hm : (m : ℝ) ≠ 0) :
    σ2 ≤ ∫ ω, avgSqPredErr yhat (fun i => y i ω) ∂μ := by
  rw [E_avgSqPredErr N yhat hm]
  exact le_add_of_nonneg_right
    (div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg m))

/-- 平均预测误差的方差：`Var[(1 / m)∑ᵢ (yᵢ - ŷᵢ)] = σ² / m`。 -/
theorem Var_avgPredErr (N : PredDataModel μ y mean σ2) (yhat : Fin m → ℝ) (hm : (m : ℝ) ≠ 0) :
    variance (fun ω => avgPredErr yhat (fun i => y i ω)) μ = σ2 / (m : ℝ) := by
  have hfun : (fun ω => avgPredErr yhat (fun i => y i ω))
      = fun ω => linComb (fun _ : Fin m => (m : ℝ)⁻¹) y ω + (-((∑ i, yhat i) / (m : ℝ))) := by
    funext ω
    rw [avgPredErr, Finset.sum_sub_distrib, sub_div]
    have h1 : (∑ i, y i ω) / (m : ℝ) = ∑ i, (m : ℝ)⁻¹ * y i ω := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv, mul_comm]
    rw [h1]
    simp only [linComb]
    ring
  rw [hfun, variance_add_const (memLp_linComb _ y N.memLp).aestronglyMeasurable,
    variance_sum_coef _ y N.memLp N.indep]
  have hsum : ∑ i, ((m : ℝ)⁻¹) ^ 2 * variance (y i) μ = σ2 / (m : ℝ) := by
    simp only [N.varm, sum_const_real]
    field_simp
  exact hsum

/-- 估计样本的 `E[MS_Res] = σ²` 不超过新数据的期望平均平方预测误差。 -/
theorem E_MSRes_le_E_avgSqPredErr {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {yEst : Fin n → Ω → ℝ} {β : Fin p → ℝ}
    (M : MLRModel μ X yEst β σ2) (hX : IsUnit (Xᵀ * X).det) (hdf : (n : ℝ) - (p : ℝ) ≠ 0)
    (N : PredDataModel μ y mean σ2) (yhat : Fin m → ℝ) (hm : (m : ℝ) ≠ 0) :
    ∫ ω, SSERV X yEst ω / ((n : ℝ) - (p : ℝ)) ∂μ
      ≤ ∫ ω, avgSqPredErr yhat (fun i => y i ω) ∂μ := by
  rw [E_MSRes' M hX hdf]
  exact le_E_avgSqPredErr N yhat hm

end NewData

end Mat314
