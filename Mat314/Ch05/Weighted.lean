/-
# 广义最小二乘与加权最小二乘

误差协方差为 `σ²V` 时，取 `K` 使 `KᵀK = V`，把 `y`、`X` 都乘上 `K⁻¹` 就回到普通最小二乘，
于是 `β̂ = (X′V⁻¹X)⁻¹X′V⁻¹y`。记精度矩阵 `W = V⁻¹`，就是
`β̂ = (X′WX)⁻¹X′Wy`——加权最小二乘。

本章只处理估计量本身的代数：正规方程、与缩放后普通最小二乘的等价性、
以及最小化 `∑ᵢwᵢ(yᵢ - (Xβ)ᵢ)²`。
-/
import Mat314.Ch03.Matrix

namespace Mat314

open Finset Matrix
open scoped Matrix

variable {n p : ℕ}

/-- 加权（广义）最小二乘估计 `β̂ = (X′WX)⁻¹X′Wy`。 -/
noncomputable def wlsBeta (X : Matrix (Fin n) (Fin p) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) : Fin p → ℝ :=
  (Xᵀ * W * X)⁻¹ *ᵥ ((Xᵀ * W) *ᵥ y)

/-- `(DX)′(DX) = X′(D′D)X`。 -/
lemma gram_mul (D : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    (D * X)ᵀ * (D * X) = Xᵀ * (Dᵀ * D) * X := by
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc (Xᵀ * Dᵀ) D X,
    ← Matrix.mul_assoc Xᵀ Dᵀ D]

/-- `(DX)′(Dy) = X′(D′D)y`。 -/
lemma gram_vec (D : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) :
    (D * X)ᵀ *ᵥ (D *ᵥ y) = (Xᵀ * (Dᵀ * D)) *ᵥ y := by
  rw [Matrix.transpose_mul, mulVec_mulVec, ← Matrix.mul_assoc Xᵀ Dᵀ D]

/-- 加权最小二乘 = 把数据按 `D` 缩放后的普通最小二乘（`D′D = W`）。 -/
theorem wlsBeta_eq_betaHat (D : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) (hD : Dᵀ * D = W) :
    wlsBeta X W y = betaHat (D * X) (D *ᵥ y) := by
  simp only [wlsBeta, betaHat, gram_mul D X, gram_vec D X y, hD]

/-- `W = I` 时退化为普通最小二乘。 -/
theorem wlsBeta_one (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    wlsBeta X 1 y = betaHat X y := by
  have h := wlsBeta_eq_betaHat (1 : Matrix (Fin n) (Fin n) ℝ) X 1 y (by simp)
  simpa using h

/-- 加权正规方程 `(X′WX)β̂ = X′Wy`。 -/
lemma wls_normal_equation (X : Matrix (Fin n) (Fin p) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) (hW : IsUnit ((Xᵀ * W * X).det)) :
    (Xᵀ * W * X) *ᵥ wlsBeta X W y = (Xᵀ * W) *ᵥ y := by
  rw [wlsBeta, mulVec_mulVec, mul_nonsing_inv (A := Xᵀ * W * X) hW, one_mulVec]

/-! ### 加权残差平方和 -/

/-- 加权残差平方和 `∑ᵢ wᵢ(yᵢ - (Xβ)ᵢ)²`。 -/
noncomputable def wSSE (X : Matrix (Fin n) (Fin p) ℝ) (w : Fin n → ℝ) (y : Fin n → ℝ)
    (β : Fin p → ℝ) : ℝ :=
  ∑ i, w i * (y i - (X *ᵥ β) i) ^ 2

/-- 对角矩阵乘向量：逐元素相乘。 -/
lemma diagonal_mulVec_apply (d v : Fin n → ℝ) (i : Fin n) :
    (diagonal d *ᵥ v) i = d i * v i := by
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul]

/-- 取 `wᵢ = dᵢ²` 时，加权平方和等于按行缩放 `dᵢ` 后的普通平方和。 -/
theorem wSSE_eq_sse (X : Matrix (Fin n) (Fin p) ℝ) (d : Fin n → ℝ) (y : Fin n → ℝ)
    (β : Fin p → ℝ) :
    wSSE X (fun i => (d i) ^ 2) y β = SSE (diagonal d * X) (diagonal d *ᵥ y) β := by
  simp only [wSSE, SSE]
  have hvec : diagonal d *ᵥ y - (diagonal d * X) *ᵥ β = diagonal d *ᵥ (y - X *ᵥ β) := by
    rw [mulVec_sub, mulVec_mulVec]
  rw [hvec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagonal_mulVec_apply, Pi.sub_apply]
  ring

/-- `wlsBeta` 最小化加权残差平方和。 -/
theorem wSSE_min (X : Matrix (Fin n) (Fin p) ℝ) (d : Fin n → ℝ) (y : Fin n → ℝ)
    (β : Fin p → ℝ) (hW : IsUnit ((Xᵀ * (diagonal d * diagonal d) * X).det)) :
    wSSE X (fun i => (d i) ^ 2) y (wlsBeta X (diagonal d * diagonal d) y)
      ≤ wSSE X (fun i => (d i) ^ 2) y β := by
  rw [wSSE_eq_sse X d y, wSSE_eq_sse X d y]
  have hD : (diagonal d)ᵀ * diagonal d = diagonal d * diagonal d := by
    rw [Matrix.diagonal_transpose]
  have hX' : IsUnit (((diagonal d * X)ᵀ * (diagonal d * X)).det) := by
    rw [gram_mul, Matrix.diagonal_transpose]
    exact hW
  have h := SSE_min (diagonal d * X) (diagonal d *ᵥ y) β hX'
  rw [← wlsBeta_eq_betaHat (diagonal d) X (diagonal d * diagonal d) y hD] at h
  exact h

end Mat314
