import Mat314.Ch02.Correlation
import Mat314.Ch03.Moments

/-!
# 多重共线性

单位长度标准化后 `W′W` 为回归量之间的相关矩阵；两回归量情形下其逆具有显式形式，
方差按 `1 / (1 - r²)` 膨胀。方差膨胀因子 `VIF = 1 / (1 - R²)` 与 `(W′W)⁻¹` 的对角元一致。
-/

namespace Mat314

open Matrix
open scoped Matrix

/-! ### 单位长度标准化 -/

section Scaling

variable {n k : ℕ}

/-- 单位长度标准化回归量：`wᵢ = (xᵢ - x̄) / √Sₓₓ`。 -/
noncomputable def wScale (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (x i - xbar x) / Real.sqrt (Sxx x)

/-- 标准化回归量均值为零：`∑ᵢ wᵢ = 0`。 -/
theorem sum_wScale (x : Fin n → ℝ) (hx : 0 < Sxx x) : ∑ i, wScale x i = 0 := by
  have hn : (n : ℝ) ≠ 0 := by
    intro h0
    have hn0 : n = 0 := by exact_mod_cast h0
    subst hn0
    simp [Sxx, xbar] at hx
  simp only [wScale, ← Finset.sum_div, sum_sub_xbar x hn, zero_div]

/-- 标准化回归量长度为 `1`：`∑ᵢ wᵢ² = 1`。 -/
theorem sum_wScale_sq (x : Fin n → ℝ) (hx : 0 < Sxx x) : ∑ i, wScale x i ^ 2 = 1 := by
  have h : ∑ i, wScale x i ^ 2 = (∑ i, (x i - xbar x) ^ 2) / Sxx x := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [wScale, div_pow, Real.sq_sqrt (le_of_lt hx)]
  rw [h, ← Sxx, div_self (ne_of_gt hx)]

/-- 两个标准化回归量的内积等于其样本相关系数：`∑ᵢ wᵢz̃ᵢ = r`。 -/
theorem sum_wScale_mul (x z : Fin n → ℝ) (hx : 0 < Sxx x) :
    ∑ i, wScale x i * wScale z i = r x z := by
  rw [r, Sxy, Syy, Real.sqrt_mul (le_of_lt hx), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [wScale, wScale, div_mul_div_comm]

/-- 回归量与自身的相关系数为 `1`：`r(x, x) = 1`。 -/
theorem r_self (x : Fin n → ℝ) (hx : 0 < Sxx x) : r x x = 1 := by
  have hSxy : Sxy x x = Sxx x := by simp [Sxy, Sxx, sq]
  rw [r, hSxy, ← sq, Real.sqrt_sq (le_of_lt hx), div_self (ne_of_gt hx)]

/-- 逐列单位长度标准化的设计矩阵 `W`。 -/
noncomputable def wMat (X : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j => wScale (fun t => X t j) i

/-- `(W′W)ⱼₗ` 等于第 `j`、`l` 列的样本相关系数。 -/
theorem gram_wMat (X : Matrix (Fin n) (Fin k) ℝ) (hX : ∀ j, 0 < Sxx fun t => X t j)
    (j l : Fin k) :
    ((wMat X)ᵀ * wMat X) j l = r (fun t => X t j) (fun t => X t l) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, wMat, Matrix.of_apply]
  exact sum_wScale_mul _ _ (hX j)

/-- `W′W` 的对角元全为 `1`。 -/
theorem gram_wMat_diag (X : Matrix (Fin n) (Fin k) ℝ) (hX : ∀ j, 0 < Sxx fun t => X t j)
    (j : Fin k) : ((wMat X)ᵀ * wMat X) j j = 1 := by
  rw [gram_wMat X hX j j]
  exact r_self _ (hX j)

end Scaling

/-! ### 两回归量情形 -/

/-- 两回归量的相关矩阵 `[[1, r], [r, 1]]`。 -/
def corrMat2 (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, r; r, 1]

/-- 两回归量相关矩阵的行列式：`det = 1 - r²`。 -/
theorem det_corrMat2 (r : ℝ) : (corrMat2 r).det = 1 - r ^ 2 := by
  rw [corrMat2, Matrix.det_fin_two]
  simp
  ring

/-- `1 - r² ≠ 0` 时相关矩阵的逆：`(1 - r²)⁻¹ • [[1, -r], [-r, 1]]`。 -/
theorem inv_corrMat2 (r : ℝ) (h : 1 - r ^ 2 ≠ 0) :
    (corrMat2 r)⁻¹ = (1 - r ^ 2)⁻¹ • !![1, -r; -r, 1] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corrMat2, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- 相关矩阵逆的对角元为 `1 / (1 - r²)`。 -/
theorem corrMat2_inv_diag (r : ℝ) (h : 1 - r ^ 2 ≠ 0) (j : Fin 2) :
    (corrMat2 r)⁻¹ j j = 1 / (1 - r ^ 2) := by
  rw [inv_corrMat2 r h]
  fin_cases j <;> simp [Matrix.smul_apply]

section TwoRegressors

open MeasureTheory ProbabilityTheory

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Matrix (Fin n) (Fin 2) ℝ} {y : Fin n → Ω → ℝ} {β : Fin 2 → ℝ} {σ2 : ℝ}

/-- 当 `X′X` 为两回归量相关矩阵时，`Var[β̂ⱼ] = σ² / (1 - r²)`。 -/
theorem Var_betaHat_two (M : MLRModel μ X y β σ2) (r : ℝ) (hX : Xᵀ * X = corrMat2 r)
    (h : 1 - r ^ 2 ≠ 0) (j : Fin 2) :
    variance (betaHatRV X y j) μ = σ2 / (1 - r ^ 2) := by
  have hunit : IsUnit (Xᵀ * X).det := by
    rw [hX, det_corrMat2]
    exact isUnit_iff_ne_zero.2 h
  rw [Var_betaHat M hunit j, hX, corrMat2_inv_diag r h j]
  ring

end TwoRegressors

/-! ### 方差膨胀因子 -/

section VIF

variable {n : ℕ}

/-- 方差膨胀因子：`VIF = 1 / (1 - R²)`。 -/
noncomputable def vif (R2 : ℝ) : ℝ := 1 / (1 - R2)

/-- `0 ≤ R² < 1` 时 `VIF ≥ 1`。 -/
theorem one_le_vif (R2 : ℝ) (h0 : 0 ≤ R2) (h1 : R2 < 1) : 1 ≤ vif R2 := by
  rw [vif, one_le_div (by linarith)]
  linarith

/-- `VIF` 在 `R² < 1` 上单调递增。 -/
theorem vif_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) : vif a ≤ vif b := by
  rw [vif, vif]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- 两回归量情形下 `VIF` 与 `(W′W)⁻¹` 的对角元一致：`1 / (1 - R²) = 1 / (1 - r²)`。 -/
theorem vif_eq_inv_diag (x z : Fin n → ℝ) (hx : 0 < Sxx x) (hz : 0 < Sxx z)
    (hr : r x z ^ 2 ≠ 1) : vif (R2 x z) = (corrMat2 (r x z))⁻¹ 0 0 := by
  have h : 1 - r x z ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  rw [vif, ← r_sq_eq_R2 x z hx hz, ← corrMat2_inv_diag (r x z) h 0]

end VIF

end Mat314
