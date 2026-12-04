/-
# 指示变量

定性变量用 0/1 指示变量编码后，回归模型在每一个水平上退化成一条直线。
讲义里那些表——两水平、三水平、两个因子、交互、分配编码——都是把指示变量的
取值代进线性预测子的结果，本章把它们逐条写成定理。

加法模型给出一族**平行线**：斜率恒为 `β₁`，只有截距随水平变，`γᵢ` 就是水平 `i`
与参照水平在控制 `x₁` 后的均值差。交互模型让斜率也随水平变，于是
「两条线是否重合」「是否平行」就分别等价于两组参数是否为零。

分配编码是另一条路：给水平硬性安上 1, 2, 3, 4 这样的刻度，相邻水平差恒为 `β₂`——
这就是讲义说的「分配编码给水平施加了特定的度量，而指示变量不施加」。
-/
import Mat314.Ch03.Matrix

namespace Mat314

/-! ### 一个定性因子 -/

/-- 两水平的加法模型 `E(y) = β₀ + β₁x₁ + β₂x₂`，`x₂ = 0` 为参照水平。 -/
def addModel2 (b0 b1 b2 x1 x2 : ℝ) : ℝ := b0 + b1 * x1 + b2 * x2

/-- 表：两水平的响应函数。 -/
theorem addModel2_table (b0 b1 b2 x1 : ℝ) :
    addModel2 b0 b1 b2 x1 0 = b0 + b1 * x1 ∧
    addModel2 b0 b1 b2 x1 1 = (b0 + b2) + b1 * x1 := by
  refine ⟨?_, ?_⟩ <;> simp only [addModel2] <;> ring

/-- 两条线平行：每个水平上 `x₁` 增加 `h`，响应都增加 `β₁h`。 -/
theorem addModel2_parallel (b0 b1 b2 u h : ℝ) :
    addModel2 b0 b1 b2 (u + h) 0 - addModel2 b0 b1 b2 u 0 = b1 * h ∧
    addModel2 b0 b1 b2 (u + h) 1 - addModel2 b0 b1 b2 u 1 = b1 * h := by
  refine ⟨?_, ?_⟩ <;> simp only [addModel2] <;> ring

/-- `β₂` 是控制 `x₁` 后两水平的均值差。 -/
theorem addModel2_diff (b0 b1 b2 x1 : ℝ) :
    addModel2 b0 b1 b2 x1 1 - addModel2 b0 b1 b2 x1 0 = b2 := by
  simp only [addModel2]
  ring

/-- 三水平的加法模型 `E(y) = β₀ + β₁x₁ + β₂x₂ + β₃x₃`，`A` 为参照水平。 -/
def addModel3 (b0 b1 b2 b3 x1 x2 x3 : ℝ) : ℝ := b0 + b1 * x1 + b2 * x2 + b3 * x3

/-- 表：三个水平的响应函数，三条平行线，`β₂`、`β₃` 分别是 `B`、`C` 与 `A` 的截距差。 -/
theorem addModel3_table (b0 b1 b2 b3 x1 : ℝ) :
    addModel3 b0 b1 b2 b3 x1 0 0 = b0 + b1 * x1 ∧
    addModel3 b0 b1 b2 b3 x1 1 0 = (b0 + b2) + b1 * x1 ∧
    addModel3 b0 b1 b2 b3 x1 0 1 = (b0 + b3) + b1 * x1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [addModel3] <;> ring

/-- 指示变量编码不施加任何度量：任意给定两个水平差，都有参数实现它。 -/
theorem addModel3_diff_free (b0 b1 d2 d3 : ℝ) :
    ∃ b2 b3 : ℝ,
      addModel3 b0 b1 b2 b3 0 1 0 - addModel3 b0 b1 b2 b3 0 0 0 = d2 ∧
      addModel3 b0 b1 b2 b3 0 0 1 - addModel3 b0 b1 b2 b3 0 0 0 = d3 := by
  refine ⟨d2, d3, ?_, ?_⟩ <;> simp only [addModel3] <;> ring

/-! ### 交互模型 -/

/-- 两水平的交互模型 `E(y) = β₀ + β₁x₁ + β₂x₂ + β₃x₁x₂`。 -/
def interModel2 (b0 b1 b2 b3 x1 x2 : ℝ) : ℝ :=
  b0 + b1 * x1 + b2 * x2 + b3 * (x1 * x2)

/-- 表：交互模型下两个水平的截距与斜率都不同。 -/
theorem interModel2_table (b0 b1 b2 b3 x1 : ℝ) :
    interModel2 b0 b1 b2 b3 x1 0 = b0 + b1 * x1 ∧
    interModel2 b0 b1 b2 b3 x1 1 = (b0 + b2) + (b1 + b3) * x1 := by
  refine ⟨?_, ?_⟩ <;> simp only [interModel2] <;> ring

/-- 两条线**重合** ⟺ `β₂ = β₃ = 0`。 -/
theorem interModel2_identical_iff (b0 b1 b2 b3 : ℝ) :
    (∀ x1, interModel2 b0 b1 b2 b3 x1 0 = interModel2 b0 b1 b2 b3 x1 1)
      ↔ b2 = 0 ∧ b3 = 0 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [interModel2, mul_zero, add_zero, mul_one] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    intro x1
    simp only [interModel2]
    ring

/-- 两条线**平行** ⟺ `β₃ = 0`：定性变量与定量变量没有交互。 -/
theorem interModel2_parallel_iff (b0 b1 b2 b3 : ℝ) :
    (∀ x1 h, interModel2 b0 b1 b2 b3 (x1 + h) 0 - interModel2 b0 b1 b2 b3 x1 0
      = interModel2 b0 b1 b2 b3 (x1 + h) 1 - interModel2 b0 b1 b2 b3 x1 1)
      ↔ b3 = 0 := by
  constructor
  · intro h
    have h1 := h 0 1
    simp only [interModel2, mul_zero, add_zero, mul_one] at h1
    linarith
  · rintro rfl
    intro x1 h
    simp only [interModel2]
    ring

/-! ### 两个定性因子 -/

/-- 两个两水平因子的加法模型 `E(y) = β₀ + β₁x₁ + β₂x₂ + β₃x₃`。 -/
def addModel2f (b0 b1 b2 b3 x1 x2 x3 : ℝ) : ℝ := b0 + b1 * x1 + b2 * x2 + b3 * x3

/-- 表：两个因子的四种组合，四条平行线。 -/
theorem addModel2f_table (b0 b1 b2 b3 x1 : ℝ) :
    addModel2f b0 b1 b2 b3 x1 0 0 = b0 + b1 * x1 ∧
    addModel2f b0 b1 b2 b3 x1 1 0 = (b0 + b2) + b1 * x1 ∧
    addModel2f b0 b1 b2 b3 x1 0 1 = (b0 + b3) + b1 * x1 ∧
    addModel2f b0 b1 b2 b3 x1 1 1 = (b0 + b2 + b3) + b1 * x1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [addModel2f] <;> ring

/-- 两个因子各自与 `x₁` 交互：`E(y) = β₀ + β₁x₁ + β₂x₂ + β₃x₃ + β₄x₁x₂ + β₅x₁x₃`。 -/
def interModel2fs (b0 b1 b2 b3 b4 b5 x1 x2 x3 : ℝ) : ℝ :=
  b0 + b1 * x1 + b2 * x2 + b3 * x3 + b4 * (x1 * x2) + b5 * (x1 * x3)

/-- 表：斜率也随因子变，四条不平行线。 -/
theorem interModel2fs_table (b0 b1 b2 b3 b4 b5 x1 : ℝ) :
    interModel2fs b0 b1 b2 b3 b4 b5 x1 0 0 = b0 + b1 * x1 ∧
    interModel2fs b0 b1 b2 b3 b4 b5 x1 1 0 = (b0 + b2) + (b1 + b4) * x1 ∧
    interModel2fs b0 b1 b2 b3 b4 b5 x1 0 1 = (b0 + b3) + (b1 + b5) * x1 ∧
    interModel2fs b0 b1 b2 b3 b4 b5 x1 1 1
      = (b0 + b2 + b3) + (b1 + b4 + b5) * x1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [interModel2fs] <;> ring

/-- 再加 `β₆x₂x₃`，让截距有额外自由度。 -/
def interModel2fi (b0 b1 b2 b3 b4 b5 b6 x1 x2 x3 : ℝ) : ℝ :=
  b0 + b1 * x1 + b2 * x2 + b3 * x3 + b4 * (x1 * x2) + b5 * (x1 * x3)
    + b6 * (x2 * x3)

/-- 表：`β₆x₂x₃` 不含 `x₁`，所以它落在**截距**上（讲义那张表把它写进斜率，
与该表自己标注的「add flexibility to the intercepts」矛盾，此处按数学事实更正）。 -/
theorem interModel2fi_table (b0 b1 b2 b3 b4 b5 b6 x1 : ℝ) :
    interModel2fi b0 b1 b2 b3 b4 b5 b6 x1 0 0 = b0 + b1 * x1 ∧
    interModel2fi b0 b1 b2 b3 b4 b5 b6 x1 1 0 = (b0 + b2) + (b1 + b4) * x1 ∧
    interModel2fi b0 b1 b2 b3 b4 b5 b6 x1 0 1 = (b0 + b3) + (b1 + b5) * x1 ∧
    interModel2fi b0 b1 b2 b3 b4 b5 b6 x1 1 1
      = (b0 + b2 + b3 + b6) + (b1 + b4 + b5) * x1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [interModel2fi] <;> ring

/-! ### 分配编码 -/

/-- 分配编码 `E(y) = β₀ + β₁x₁ + β₂x₂`，`x₂` 取 1, 2, 3, 4。 -/
def allocModel (b0 b1 b2 x1 x2 : ℝ) : ℝ := b0 + b1 * x1 + b2 * x2

/-- 表：分配编码下四个水平的截距随编码线性增长。 -/
theorem allocModel_table (b0 b1 b2 x1 : ℝ) :
    allocModel b0 b1 b2 x1 1 = (b0 + b2) + b1 * x1 ∧
    allocModel b0 b1 b2 x1 2 = (b0 + 2 * b2) + b1 * x1 ∧
    allocModel b0 b1 b2 x1 3 = (b0 + 3 * b2) + b1 * x1 ∧
    allocModel b0 b1 b2 x1 4 = (b0 + 4 * b2) + b1 * x1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [allocModel] <;> ring

/-- 分配编码给水平之间安上了等距刻度：相邻水平差恒为 `β₂`，不管跨越的是哪两级。
「中央空调与热泵的差」被强行写成与「窗式与无空调的差」一样。 -/
theorem allocModel_equal_spacing (b0 b1 b2 x1 k : ℝ) :
    allocModel b0 b1 b2 x1 (k + 1) - allocModel b0 b1 b2 x1 k = b2 := by
  simp only [allocModel]
  ring

end Mat314
