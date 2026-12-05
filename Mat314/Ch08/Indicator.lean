import Mathlib.Tactic

/-!
# 指示变量与编码方式

定性变量的 0/1 指示变量编码（单因子加法模型、交互模型、双因子加法与交互模型）
及分配编码下的回归响应函数结构。
-/

namespace Mat314

/-! ### 单定性因子加法模型 -/

/-- 两水平加法模型：`E[y] = β₀ + β₁x₁ + β₂x₂`（`x₂ = 0` 为参照水平）。 -/
def addModel2 (b0 b1 b2 x1 x2 : ℝ) : ℝ := b0 + b1 * x1 + b2 * x2

/-- 两水平加法模型在两个水平上的响应函数。 -/
theorem addModel2_table (b0 b1 b2 x1 : ℝ) :
    addModel2 b0 b1 b2 x1 0 = b0 + b1 * x1 ∧
    addModel2 b0 b1 b2 x1 1 = (b0 + b2) + b1 * x1 := by
  refine ⟨?_, ?_⟩ <;> simp only [addModel2] <;> ring

/-- 平行性：两水平加法模型下，各水平斜率均为 `β₁`。 -/
theorem addModel2_parallel (b0 b1 b2 u h : ℝ) :
    addModel2 b0 b1 b2 (u + h) 0 - addModel2 b0 b1 b2 u 0 = b1 * h ∧
    addModel2 b0 b1 b2 (u + h) 1 - addModel2 b0 b1 b2 u 1 = b1 * h := by
  refine ⟨?_, ?_⟩ <;> simp only [addModel2] <;> ring

/-- `β₂` 为控制 `x₁` 后两水平的均值差。 -/
theorem addModel2_diff (b0 b1 b2 x1 : ℝ) :
    addModel2 b0 b1 b2 x1 1 - addModel2 b0 b1 b2 x1 0 = b2 := by
  simp only [addModel2]
  ring

/-- 三水平加法模型：`E[y] = β₀ + β₁x₁ + β₂x₂ + β₃x₃`（`(0, 0)` 为参照水平）。 -/
def addModel3 (b0 b1 b2 b3 x1 x2 x3 : ℝ) : ℝ := b0 + b1 * x1 + b2 * x2 + b3 * x3

/-- 三水平加法模型在三个水平上的响应函数。 -/
theorem addModel3_table (b0 b1 b2 b3 x1 : ℝ) :
    addModel3 b0 b1 b2 b3 x1 0 0 = b0 + b1 * x1 ∧
    addModel3 b0 b1 b2 b3 x1 1 0 = (b0 + b2) + b1 * x1 ∧
    addModel3 b0 b1 b2 b3 x1 0 1 = (b0 + b3) + b1 * x1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [addModel3] <;> ring

/-- 指示变量不施加水平间度量约束：任意给定两个水平差均可由参数实现。 -/
theorem addModel3_diff_free (b0 b1 d2 d3 : ℝ) :
    ∃ b2 b3 : ℝ,
      addModel3 b0 b1 b2 b3 0 1 0 - addModel3 b0 b1 b2 b3 0 0 0 = d2 ∧
      addModel3 b0 b1 b2 b3 0 0 1 - addModel3 b0 b1 b2 b3 0 0 0 = d3 := by
  refine ⟨d2, d3, ?_, ?_⟩ <;> simp only [addModel3] <;> ring

/-! ### 单定性因子交互模型 -/

/-- 两水平交互模型：`E[y] = β₀ + β₁x₁ + β₂x₂ + β₃x₁x₂`。 -/
def interModel2 (b0 b1 b2 b3 x1 x2 : ℝ) : ℝ :=
  b0 + b1 * x1 + b2 * x2 + b3 * (x1 * x2)

/-- 两水平交互模型在两个水平上的响应函数。 -/
theorem interModel2_table (b0 b1 b2 b3 x1 : ℝ) :
    interModel2 b0 b1 b2 b3 x1 0 = b0 + b1 * x1 ∧
    interModel2 b0 b1 b2 b3 x1 1 = (b0 + b2) + (b1 + b3) * x1 := by
  refine ⟨?_, ?_⟩ <;> simp only [interModel2] <;> ring

/-- 两条回归线重合 `↔ β₂ = 0 ∧ β₃ = 0`。 -/
theorem interModel2_identical_iff (b0 b1 b2 b3 : ℝ) :
    (∀ x1, interModel2 b0 b1 b2 b3 x1 0 = interModel2 b0 b1 b2 b3 x1 1)
      ↔ b2 = 0 ∧ b3 = 0 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [interModel2, mul_zero, add_zero, mul_one] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩ x1
    simp only [interModel2]
    ring

/-- 两条回归线平行 `↔ β₃ = 0`。 -/
theorem interModel2_parallel_iff (b0 b1 b2 b3 : ℝ) :
    (∀ x1 h, interModel2 b0 b1 b2 b3 (x1 + h) 0 - interModel2 b0 b1 b2 b3 x1 0
      = interModel2 b0 b1 b2 b3 (x1 + h) 1 - interModel2 b0 b1 b2 b3 x1 1)
      ↔ b3 = 0 := by
  constructor
  · intro h
    have h1 := h 0 1
    simp only [interModel2, mul_zero, add_zero, mul_one] at h1
    linarith
  · rintro rfl x1 h
    simp only [interModel2]
    ring

/-! ### 双定性因子模型 -/

/-- 双二水平因子加法模型：`E[y] = β₀ + β₁x₁ + β₂x₂ + β₃x₃`。 -/
abbrev addModel2f (b0 b1 b2 b3 x1 x2 x3 : ℝ) : ℝ := addModel3 b0 b1 b2 b3 x1 x2 x3

/-- 双因子加法模型在四种水平组合上的响应函数。 -/
theorem addModel2f_table (b0 b1 b2 b3 x1 : ℝ) :
    addModel2f b0 b1 b2 b3 x1 0 0 = b0 + b1 * x1 ∧
    addModel2f b0 b1 b2 b3 x1 1 0 = (b0 + b2) + b1 * x1 ∧
    addModel2f b0 b1 b2 b3 x1 0 1 = (b0 + b3) + b1 * x1 ∧
    addModel2f b0 b1 b2 b3 x1 1 1 = (b0 + b2 + b3) + b1 * x1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [addModel2f, addModel3] <;> ring

/-- 双因子各自与定量变量 `x₁` 交互的模型：`E[y] = β₀ + β₁x₁ + β₂x₂ + β₃x₃ + β₄x₁x₂ + β₅x₁x₃`。 -/
def interModel2fs (b0 b1 b2 b3 b4 b5 x1 x2 x3 : ℝ) : ℝ :=
  b0 + b1 * x1 + b2 * x2 + b3 * x3 + b4 * (x1 * x2) + b5 * (x1 * x3)

/-- 双因子与 `x₁` 交互模型在四种水平组合上的响应函数。 -/
theorem interModel2fs_table (b0 b1 b2 b3 b4 b5 x1 : ℝ) :
    interModel2fs b0 b1 b2 b3 b4 b5 x1 0 0 = b0 + b1 * x1 ∧
    interModel2fs b0 b1 b2 b3 b4 b5 x1 1 0 = (b0 + b2) + (b1 + b4) * x1 ∧
    interModel2fs b0 b1 b2 b3 b4 b5 x1 0 1 = (b0 + b3) + (b1 + b5) * x1 ∧
    interModel2fs b0 b1 b2 b3 b4 b5 x1 1 1 = (b0 + b2 + b3) + (b1 + b4 + b5) * x1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [interModel2fs] <;> ring

/-- 含两定性因子交互项 `β₆x₂x₃` 的模型。 -/
def interModel2fi (b0 b1 b2 b3 b4 b5 b6 x1 x2 x3 : ℝ) : ℝ :=
  b0 + b1 * x1 + b2 * x2 + b3 * x3 + b4 * (x1 * x2) + b5 * (x1 * x3) + b6 * (x2 * x3)

/-- 含 `β₆x₂x₃` 交互项时四种水平组合的响应函数，`β₆` 仅作用于截距。 -/
theorem interModel2fi_table (b0 b1 b2 b3 b4 b5 b6 x1 : ℝ) :
    interModel2fi b0 b1 b2 b3 b4 b5 b6 x1 0 0 = b0 + b1 * x1 ∧
    interModel2fi b0 b1 b2 b3 b4 b5 b6 x1 1 0 = (b0 + b2) + (b1 + b4) * x1 ∧
    interModel2fi b0 b1 b2 b3 b4 b5 b6 x1 0 1 = (b0 + b3) + (b1 + b5) * x1 ∧
    interModel2fi b0 b1 b2 b3 b4 b5 b6 x1 1 1 = (b0 + b2 + b3 + b6) + (b1 + b4 + b5) * x1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [interModel2fi] <;> ring

/-! ### 分配编码 -/

/-- 分配编码模型：`E[y] = β₀ + β₁x₁ + β₂x₂`（`x₂` 取等距整数刻度）。 -/
abbrev allocModel (b0 b1 b2 x1 x2 : ℝ) : ℝ := addModel2 b0 b1 b2 x1 x2

/-- 分配编码在编码值 `1, 2, 3, 4` 处的响应函数。 -/
theorem allocModel_table (b0 b1 b2 x1 : ℝ) :
    allocModel b0 b1 b2 x1 1 = (b0 + b2) + b1 * x1 ∧
    allocModel b0 b1 b2 x1 2 = (b0 + 2 * b2) + b1 * x1 ∧
    allocModel b0 b1 b2 x1 3 = (b0 + 3 * b2) + b1 * x1 ∧
    allocModel b0 b1 b2 x1 4 = (b0 + 4 * b2) + b1 * x1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [allocModel, addModel2] <;> ring

/-- 分配编码的等距约束：相邻编码水平之差恒为 `β₂`。 -/
theorem allocModel_equal_spacing (b0 b1 b2 x1 k : ℝ) :
    allocModel b0 b1 b2 x1 (k + 1) - allocModel b0 b1 b2 x1 k = b2 := by
  simp only [allocModel, addModel2]
  ring

end Mat314
