/-
# 方差分析的回归提法

单因子三水平的方差分析模型 `yᵢⱼ = μᵢ + εᵢⱼ` 可以写成回归模型
`E(y) = β₀ + β₁x₁ + β₂x₂`（`x₁`、`x₂` 是指示变量，水平 3 为参照），
两者参数的关系是

  `μ₁ = β₀ + β₁`，`μ₂ = β₀ + β₂`，`μ₃ = β₀`。

于是「三个均值相等」就等价于「两个回归系数同时为零」，方差分析的 F 检验
与回归的整体检验是同一件事。这一节还验证讲义给出的设计矩阵满秩，
从而第三章的 `β̂ = (X′X)⁻¹X′y` 在这个模型上确实有定义。
-/
import Mat314.Ch03.Matrix

namespace Mat314

open Matrix

/-! ### 参数关系与假设检验 -/

/-- 三个均值相等 ⟺ 两个回归系数同时为零。 -/
theorem anova_means_eq_iff (b0 b1 b2 : ℝ) :
    (b0 + b1 = b0 + b2 ∧ b0 + b2 = b0) ↔ b1 = 0 ∧ b2 = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by ring, by ring⟩

/-- 三个水平均值反过来唯一确定三个回归参数：这正是「3 个水平只需 2 个指示变量」
的实质——多一个就冗余，少一个就区分不出水平。 -/
theorem anova_reparam (b0 b1 b2 c0 c1 c2 : ℝ)
    (h1 : b0 + b1 = c0 + c1) (h2 : b0 + b2 = c0 + c2) (h3 : b0 = c0) :
    b1 = c1 ∧ b2 = c2 := by
  exact ⟨by linarith, by linarith⟩

/-! ### 设计矩阵

三水平、每组 3 次重复的设计矩阵。
-/

/-- 三水平单因子的回归设计矩阵，每行是 `(1, x₁, x₂)`。 -/
def anovaX : Matrix (Fin 9) (Fin 3) ℝ :=
  !![1, 1, 0; 1, 1, 0; 1, 1, 0; 1, 0, 1; 1, 0, 1; 1, 0, 1; 1, 0, 0; 1, 0, 0; 1, 0, 0]

/-- `X′X` 的显式形式：对角块是各组的样本量。 -/
theorem anovaX_gram : anovaXᵀ * anovaX = !![9, 3, 3; 3, 3, 0; 3, 0, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [anovaX, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- 设计矩阵满秩，故第三章的 `β̂` 在这个模型上有定义。 -/
theorem anovaX_fullRank : IsUnit ((anovaXᵀ * anovaX).det) := by
  rw [anovaX_gram, Matrix.det_fin_three]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_fin_one]

end Mat314
