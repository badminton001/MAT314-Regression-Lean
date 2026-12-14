import Mat314.Ch02.Correlation
import Mat314.Ch03.Moments

/-!
# 多重共线性

单位长度标准化后 `W′W` 是回归量之间的相关矩阵；两个回归量时其逆有显式形式，
`|r|` 趋近 1 使 `Var[β̂]` 按 `1/(1 - r²)` 膨胀。方差膨胀因子 `VIF = 1/(1 - R²)`
是同一现象的一般写法，与 `(W′W)⁻¹` 的对角元一致。
-/

namespace Mat314

open Finset MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

variable {n k : ℕ}

/-! ### 单位长度标准化 -/

/-- 单位长度标准化回归量 `wᵢ = (xᵢ - x̄)/√Sₓₓ`。 -/
noncomputable def wScale (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (x i - xbar x) / Real.sqrt (Sxx x)

/-- 标准化回归量的均值为零。 -/
lemma sum_wScale (x : Fin n → ℝ) (hx : 0 < Sxx x) : ∑ i, wScale x i = 0 := by
  have hn : (n : ℝ) ≠ 0 := by
    rintro h0
    have hn0 : n = 0 := by exact_mod_cast h0
    subst hn0
    simp [Sxx, xbar] at hx
  simp only [wScale, ← Finset.sum_div, sum_sub_xbar x hn, zero_div]

/-- 标准化回归量的长度为 1。 -/
lemma sum_wScale_sq (x : Fin n → ℝ) (hx : 0 < Sxx x) : ∑ i, wScale x i ^ 2 = 1 := by
  have hterm : ∀ i, wScale x i ^ 2 = (x i - xbar x) ^ 2 / Sxx x := by
    intro i
    rw [wScale, div_pow, Real.sq_sqrt (le_of_lt hx)]
  simp only [hterm, ← Finset.sum_div]
  exact div_self (ne_of_gt hx)

/-- 两个标准化回归量的内积就是它们的样本相关系数。 -/
lemma sum_wScale_mul (x z : Fin n → ℝ) (hx : 0 < Sxx x) (_hz : 0 < Sxx z) :
    ∑ i, wScale x i * wScale z i = r x z := by
  have hterm : ∀ i, wScale x i * wScale z i
      = (x i - xbar x) * (z i - xbar z) / (Real.sqrt (Sxx x) * Real.sqrt (Sxx z)) := by
    intro i
    rw [wScale, wScale, div_mul_div_comm]
  simp only [hterm, ← Finset.sum_div, r, Sxy, Syy]
  rw [Real.sqrt_mul (le_of_lt hx)]

/-- 回归量与自身完全相关。 -/
lemma r_self (x : Fin n → ℝ) (hx : 0 < Sxx x) : r x x = 1 := by
  have hSxy : Sxy x x = Sxx x := by
    simp [Sxy, Sxx, pow_two]
  rw [r, hSxy, ← sq, Real.sqrt_sq (le_of_lt hx), div_self (ne_of_gt hx)]

/-- 单位长度标准化后的设计矩阵，逐列标准化。 -/
noncomputable def wMat (X : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j => wScale (fun t => X t j) i

/-- `W′W` 的 `(j, l)` 元是第 `j`、`l` 列的样本相关系数。 -/
theorem gram_wMat (X : Matrix (Fin n) (Fin k) ℝ) (hX : ∀ j, 0 < Sxx fun t => X t j)
    (j l : Fin k) :
    ((wMat X)ᵀ * wMat X) j l = r (fun t => X t j) (fun t => X t l) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, wMat, Matrix.of_apply]
  exact sum_wScale_mul _ _ (hX j) (hX l)

/-- `W′W` 的对角元全为 1。 -/
theorem gram_wMat_diag (X : Matrix (Fin n) (Fin k) ℝ) (hX : ∀ j, 0 < Sxx fun t => X t j)
    (j : Fin k) : ((wMat X)ᵀ * wMat X) j j = 1 := by
  rw [gram_wMat X hX j j]
  exact r_self _ (hX j)

/-! ### 两个回归量 -/

/-- 两个回归量的相关矩阵 `[[1, r], [r, 1]]`。 -/
def corrMat2 (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, r; r, 1]

/-- 相关矩阵的行列式为 `1 - r²`。 -/
theorem det_corrMat2 (r : ℝ) : (corrMat2 r).det = 1 - r ^ 2 := by
  rw [corrMat2, Matrix.det_fin_two]
  simp
  ring

/-- `r² ≠ 1` 时相关矩阵的逆为 `(1 - r²)⁻¹ • [[1, -r], [-r, 1]]`。 -/
theorem inv_corrMat2 (r : ℝ) (h : 1 - r ^ 2 ≠ 0) :
    (corrMat2 r)⁻¹ = (1 - r ^ 2)⁻¹ • !![1, -r; -r, 1] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corrMat2, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- 相关矩阵逆的对角元为 `1/(1 - r²)`。 -/
theorem corrMat2_inv_diag (r : ℝ) (h : 1 - r ^ 2 ≠ 0) (j : Fin 2) :
    (corrMat2 r)⁻¹ j j = 1 / (1 - r ^ 2) := by
  rw [inv_corrMat2 r h]
  fin_cases j <;> simp [Matrix.smul_apply]

/-- 两回归量时 `Var[β̂ⱼ] = σ²/(1 - r²)`。 -/
theorem var_corrMat2 (r σ2 : ℝ) (h : 1 - r ^ 2 ≠ 0) (j : Fin 2) :
    σ2 * (corrMat2 r)⁻¹ j j = σ2 / (1 - r ^ 2) := by
  rw [corrMat2_inv_diag r h j]; ring

section TwoRegressors

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Matrix (Fin n) (Fin 2) ℝ} {y : Fin n → Ω → ℝ} {β : Fin 2 → ℝ} {σ2 : ℝ}

/-- 当 `X′X` 是相关矩阵 `[[1, r], [r, 1]]` 时，`Var[β̂ⱼ] = σ²/(1 - r²)`。 -/
theorem Var_betaHat_two (M : MLRModel μ X y β σ2) (r : ℝ) (hX : Xᵀ * X = corrMat2 r)
    (h : 1 - r ^ 2 ≠ 0) (j : Fin 2) :
    variance (betaHatRV X y j) μ = σ2 / (1 - r ^ 2) := by
  have hunit : IsUnit (Xᵀ * X).det := by
    rw [hX, det_corrMat2]
    exact isUnit_iff_ne_zero.2 h
  rw [Var_betaHat M hunit j, hX, var_corrMat2 r σ2 h j]

end TwoRegressors

/-! ### 方差膨胀因子 -/

/-- 方差膨胀因子 `VIF = 1/(1 - R²)`。 -/
noncomputable def vif (R2 : ℝ) : ℝ := 1 / (1 - R2)

/-- `0 ≤ R² < 1` 时 `VIF ≥ 1`：共线性只会放大方差。 -/
theorem one_le_vif (R2 : ℝ) (h0 : 0 ≤ R2) (h1 : R2 < 1) : 1 ≤ vif R2 := by
  rw [vif, one_le_div (by linarith)]
  linarith

/-- `VIF` 在 `R² < 1` 上随 `R²` 单调递增：共线性越强，方差放大越多。 -/
theorem vif_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) : vif a ≤ vif b := by
  rw [vif, vif]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- 两个回归量时 `VIF` 与 `(W′W)⁻¹` 的对角元一致：`1/(1 - R²) = 1/(1 - r²)`。 -/
theorem vif_eq_inv_diag (x z : Fin n → ℝ) (hx : 0 < Sxx x) (hz : 0 < Sxx z)
    (hr : r x z ^ 2 ≠ 1) : vif (R2 x z) = (corrMat2 (r x z))⁻¹ 0 0 := by
  have h : 1 - r x z ^ 2 ≠ 0 := by
    intro hc
    exact hr (by linarith)
  rw [vif, ← r_sq_eq_R2 x z hx hz, ← corrMat2_inv_diag (r x z) h 0]

end Mat314
