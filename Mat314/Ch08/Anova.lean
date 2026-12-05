import Mat314.Ch03.Matrix

/-!
# 方差分析的回归提法

单因子三水平方差分析模型 `yᵢⱼ = μᵢ + εᵢⱼ` 与回归模型 `E[y] = β₀ + β₁x₁ + β₂x₂`
（水平 3 为参照，满足 `μ₁ = β₀ + β₁`、`μ₂ = β₀ + β₂`、`μ₃ = β₀`）之间的参数对应，
以及均衡设计下设计矩阵的满列秩性。
-/

namespace Mat314

open Matrix

/-! ### 参数对应与假设检验 -/

/-- 三个水平均值相等 `↔ β₁ = 0 ∧ β₂ = 0`。 -/
theorem anova_means_eq_iff (b0 b1 b2 : ℝ) :
    (b0 + b1 = b0 + b2 ∧ b0 + b2 = b0) ↔ b1 = 0 ∧ b2 = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by ring, by ring⟩

/-- 重参数化单射性：三个水平均值唯一确定三个回归参数。 -/
theorem anova_reparam (b0 b1 b2 c0 c1 c2 : ℝ)
    (h1 : b0 + b1 = c0 + c1) (h2 : b0 + b2 = c0 + c2) (h3 : b0 = c0) :
    b1 = c1 ∧ b2 = c2 :=
  ⟨by linarith, by linarith⟩

/-! ### 设计矩阵 -/

/-- 单因子三水平、每组 3 次重复的回归设计矩阵，每行为 `(1, x₁, x₂)`。 -/
def anovaX : Matrix (Fin 9) (Fin 3) ℝ :=
  !![1, 1, 0; 1, 1, 0; 1, 1, 0; 1, 0, 1; 1, 0, 1; 1, 0, 1; 1, 0, 0; 1, 0, 0; 1, 0, 0]

/-- Gram 矩阵 `X′X` 的显式形式。 -/
theorem anovaX_gram : anovaXᵀ * anovaX = !![9, 3, 3; 3, 3, 0; 3, 0, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [anovaX, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- 设计矩阵满列秩：`X′X` 可逆。 -/
theorem anovaX_fullRank : IsUnit (anovaXᵀ * anovaX).det := by
  rw [anovaX_gram, Matrix.det_fin_three]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_fin_one]

end Mat314
