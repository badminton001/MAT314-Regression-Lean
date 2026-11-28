/-
# 多元线性回归：矩阵形式

最小二乘估计 `β̂ = (X′X)⁻¹X′y`、帽子矩阵 `H = X(X′X)⁻¹X′` 与残差生成矩阵 `M = I - H`，
以及它们的对称性、幂等性、迹、对角元与残差正交性。

`hX : IsUnit (Xᵀ * X).det` 是可解性假设：设计矩阵满列秩时 `X′X` 可逆。
-/
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

namespace Mat314

open Matrix
open scoped Matrix

variable {n p : ℕ}

/-- 残差平方和 `S(β) = (y - Xβ)′(y - Xβ)`。 -/
noncomputable def SSE (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) : ℝ :=
  (y - X *ᵥ β) ⬝ᵥ (y - X *ᵥ β)

/-- 最小二乘估计 `β̂ = (X′X)⁻¹X′y`。 -/
noncomputable def betaHat (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)

/-- 拟合值 `ŷ = Xβ̂`。 -/
noncomputable def fittedVec (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  X *ᵥ betaHat X y

/-- 残差 `e = y - ŷ`。 -/
noncomputable def residVec (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  y - fittedVec X y

/-- 帽子矩阵 `H = X(X′X)⁻¹X′`。 -/
noncomputable def hatMat (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  X * (Xᵀ * X)⁻¹ * Xᵀ

/-- 残差生成矩阵 `M = I - H`。 -/
noncomputable def residMat (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - hatMat X

/-- 行向量左乘转置等于矩阵右乘。 -/
lemma vecMul_eq_mulVec_transpose (v : Fin n → ℝ) (A : Matrix (Fin n) (Fin p) ℝ) :
    v ᵥ* A = Aᵀ *ᵥ v := by
  ext j
  simp only [Matrix.vecMul, Matrix.mulVec, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm (v i) (A i j)

/-- 正规方程 `X′Xβ̂ = X′y`。 -/
lemma normal_equation (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (hX : IsUnit (Xᵀ * X).det) :
    (Xᵀ * X) *ᵥ betaHat X y = Xᵀ *ᵥ y := by
  rw [betaHat, mulVec_mulVec, mul_nonsing_inv (A := Xᵀ * X) hX, one_mulVec]

/-- `ŷ = Hy`。 -/
lemma fitted_eq_hatMat (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    fittedVec X y = hatMat X *ᵥ y := by
  rw [fittedVec, betaHat, hatMat, ← mulVec_mulVec, ← mulVec_mulVec]

/-- `e = My`。 -/
lemma resid_eq_residMat (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    residVec X y = residMat X *ᵥ y := by
  rw [residVec, fitted_eq_hatMat, residMat, sub_mulVec, one_mulVec]

/-- 残差与设计矩阵正交：`X′e = 0`。 -/
lemma transpose_mulVec_resid (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (hX : IsUnit (Xᵀ * X).det) :
    Xᵀ *ᵥ residVec X y = 0 := by
  rw [residVec, fittedVec, mulVec_sub, mulVec_mulVec, normal_equation X y hX, sub_self]

/-- 帽子矩阵对称：`H′ = H`。 -/
lemma hatMat_transpose (X : Matrix (Fin n) (Fin p) ℝ) :
    (hatMat X)ᵀ = hatMat X := by
  rw [hatMat, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv]
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- 帽子矩阵幂等：`H² = H`。 -/
lemma hatMat_mul_self (X : Matrix (Fin n) (Fin p) ℝ) (hX : IsUnit (Xᵀ * X).det) :
    hatMat X * hatMat X = hatMat X := by
  have hinner : (Xᵀ * X)⁻¹ * (Xᵀ * (X * ((Xᵀ * X)⁻¹ * Xᵀ))) = (Xᵀ * X)⁻¹ * Xᵀ := by
    rw [← Matrix.mul_assoc Xᵀ X ((Xᵀ * X)⁻¹ * Xᵀ)]
    rw [← Matrix.mul_assoc (Xᵀ * X) ((Xᵀ * X)⁻¹) Xᵀ]
    rw [mul_nonsing_inv (A := Xᵀ * X) hX, Matrix.one_mul]
  calc hatMat X * hatMat X
      = X * ((Xᵀ * X)⁻¹ * (Xᵀ * (X * ((Xᵀ * X)⁻¹ * Xᵀ)))) := by
        rw [hatMat]; simp only [Matrix.mul_assoc]
    _ = X * ((Xᵀ * X)⁻¹ * Xᵀ) := by rw [hinner]
    _ = hatMat X := by rw [hatMat]; simp only [Matrix.mul_assoc]

/-- 残差生成矩阵幂等：`M² = M`。 -/
lemma residMat_mul_self (X : Matrix (Fin n) (Fin p) ℝ) (hX : IsUnit (Xᵀ * X).det) :
    residMat X * residMat X = residMat X := by
  have hH := hatMat_mul_self X hX
  rw [residMat, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, hH]
  simp only [Matrix.one_mul]
  abel

/-- 两个投影因子正交：`MH = 0`。 -/
lemma residMat_mul_hatMat (X : Matrix (Fin n) (Fin p) ℝ) (hX : IsUnit (Xᵀ * X).det) :
    residMat X * hatMat X = 0 := by
  have hH := hatMat_mul_self X hX
  calc residMat X * hatMat X
      = 1 * hatMat X - hatMat X * hatMat X := by rw [residMat, Matrix.sub_mul]
    _ = hatMat X - hatMat X := by rw [Matrix.one_mul, hH]
    _ = 0 := sub_self _

/-- `tr H = p`，即帽子矩阵的迹等于参数个数。 -/
lemma hatMat_trace (X : Matrix (Fin n) (Fin p) ℝ) (hX : IsUnit (Xᵀ * X).det) :
    (hatMat X).trace = (p : ℝ) := by
  rw [hatMat, trace_mul_comm (X * (Xᵀ * X)⁻¹) Xᵀ]
  rw [← Matrix.mul_assoc Xᵀ X ((Xᵀ * X)⁻¹)]
  rw [mul_nonsing_inv (A := Xᵀ * X) hX, trace_one]
  simp

/-- `tr M = n - p`，即残差自由度。 -/
lemma residMat_trace (X : Matrix (Fin n) (Fin p) ℝ) (hX : IsUnit (Xᵀ * X).det) :
    (residMat X).trace = (n : ℝ) - (p : ℝ) := by
  rw [residMat, Matrix.trace_sub, Matrix.trace_one, hatMat_trace X hX]
  simp

/-- 帽矩阵的对角元：`hᵢᵢ = xᵢ′(X′X)⁻¹xᵢ`。 -/
lemma hatMat_diag (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    hatMat X i i = X i ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ X i) := by
  simp only [hatMat, Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- 残差与拟合值正交：`e′ŷ = 0`。 -/
lemma residVec_dot_fitted (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (hX : IsUnit (Xᵀ * X).det) :
    residVec X y ⬝ᵥ fittedVec X y = 0 := by
  have hnorm : (Xᵀ * X) *ᵥ betaHat X y = Xᵀ *ᵥ y := normal_equation X y hX
  have h1 : y ⬝ᵥ fittedVec X y = betaHat X y ⬝ᵥ (Xᵀ *ᵥ y) := by
    rw [fittedVec, dotProduct_mulVec, vecMul_eq_mulVec_transpose, dotProduct_comm]
  have h2 : fittedVec X y ⬝ᵥ fittedVec X y = betaHat X y ⬝ᵥ (Xᵀ *ᵥ y) := by
    rw [fittedVec, dotProduct_mulVec, vecMul_eq_mulVec_transpose, mulVec_mulVec, hnorm,
      dotProduct_comm]
  rw [residVec, sub_dotProduct, h1, h2, sub_self]

/-- 平方和分解：`SS_Res = y′y - β̂′X′y`。 -/
lemma SSE_betaHat (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (hX : IsUnit (Xᵀ * X).det) :
    SSE X y (betaHat X y) = y ⬝ᵥ y - betaHat X y ⬝ᵥ (Xᵀ *ᵥ y) := by
  have hnorm : (Xᵀ * X) *ᵥ betaHat X y = Xᵀ *ᵥ y := normal_equation X y hX
  have h1 : y ⬝ᵥ (X *ᵥ betaHat X y) = betaHat X y ⬝ᵥ (Xᵀ *ᵥ y) := by
    rw [dotProduct_mulVec, vecMul_eq_mulVec_transpose, dotProduct_comm]
  have h2 : (X *ᵥ betaHat X y) ⬝ᵥ y = betaHat X y ⬝ᵥ (Xᵀ *ᵥ y) := by
    rw [dotProduct_comm, h1]
  have h3 : (X *ᵥ betaHat X y) ⬝ᵥ (X *ᵥ betaHat X y) = betaHat X y ⬝ᵥ (Xᵀ *ᵥ y) := by
    rw [dotProduct_mulVec, vecMul_eq_mulVec_transpose, mulVec_mulVec, hnorm, dotProduct_comm]
  rw [SSE, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, h2, h3]
  ring

/-- 残差与观测值的内积等于残差平方和：`e′y = e′e`。 -/
lemma residVec_dot_y (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (hX : IsUnit (Xᵀ * X).det) :
    residVec X y ⬝ᵥ y = residVec X y ⬝ᵥ residVec X y := by
  have hsplit : y = fittedVec X y + residVec X y := by
    rw [residVec]; abel
  nth_rewrite 2 [hsplit]
  rw [dotProduct_add, residVec_dot_fitted X y hX, zero_add]

/-- 配方恒等式：`S(β) = S(β̂) + ‖X(β - β̂)‖²`。 -/
lemma SSE_decomp (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ)
    (hX : IsUnit (Xᵀ * X).det) :
    SSE X y β = SSE X y (betaHat X y)
      + (X *ᵥ (β - betaHat X y)) ⬝ᵥ (X *ᵥ (β - betaHat X y)) := by
  have hnorm : (Xᵀ * X) *ᵥ betaHat X y = Xᵀ *ᵥ y := normal_equation X y hX
  have hXe : Xᵀ *ᵥ (y - X *ᵥ betaHat X y) = 0 := by
    have h1 : Xᵀ *ᵥ (X *ᵥ betaHat X y) = Xᵀ *ᵥ y := by rw [mulVec_mulVec, hnorm]
    rw [mulVec_sub, h1, sub_self]
  set a : Fin n → ℝ := y - X *ᵥ betaHat X y with ha
  set v : Fin n → ℝ := X *ᵥ (β - betaHat X y) with hv
  have hcross : a ⬝ᵥ v = 0 := by
    rw [ha, hv, dotProduct_mulVec, vecMul_eq_mulVec_transpose, hXe]
    simp
  have hcross' : v ⬝ᵥ a = 0 := by rw [dotProduct_comm, hcross]
  have hsum : y - X *ᵥ β = a - v := by rw [ha, hv, mulVec_sub]; abel
  have hSSEb : SSE X y (betaHat X y) = a ⬝ᵥ a := by rw [SSE, ha]
  rw [SSE, hsum, hSSEb, sub_dotProduct]
  simp only [dotProduct_sub, hcross, hcross']
  ring

/-- 最小性：`β̂` 使残差平方和最小。 -/
theorem SSE_min (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ)
    (hX : IsUnit (Xᵀ * X).det) :
    SSE X y (betaHat X y) ≤ SSE X y β := by
  rw [SSE_decomp X y β hX]
  have hnn : 0 ≤ (X *ᵥ (β - betaHat X y)) ⬝ᵥ (X *ᵥ (β - betaHat X y)) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

/-- 最小点唯一：`S(β) = S(β̂)` 当且仅当拟合值相同。 -/
theorem SSE_eq_iff (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ)
    (hX : IsUnit (Xᵀ * X).det) :
    SSE X y β = SSE X y (betaHat X y) ↔ X *ᵥ β = X *ᵥ betaHat X y := by
  constructor
  · intro h
    have hv0 : (X *ᵥ (β - betaHat X y)) ⬝ᵥ (X *ᵥ (β - betaHat X y)) = 0 := by
      have hd := SSE_decomp X y β hX
      linarith
    have hv : X *ᵥ (β - betaHat X y) = 0 := dotProduct_self_eq_zero.mp hv0
    rw [mulVec_sub] at hv
    exact sub_eq_zero.mp hv
  · intro h
    rw [SSE, SSE, h]

end Mat314
