/-
# 变换的代数

两类变换的可检验内容：

* 表 5.4 的可线性化函数——取对数、取倒数之后确实变成线性模型；
* Box–Cox 幂变换——`(y^λ - 1)/λ` 在 `λ → 0` 时趋于 `ln y`，这正是 `λ = 0` 取对数的理由；
  以及剖面似然 `L(λ) = -(n/2)ln SS_Res(λ)` 与 `SS_Res` 的单调关系。
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace Mat314

open Filter Real
open scoped Topology

/-! ### 表 5.4：可线性化的函数 -/

/-- 幂律 `y = β₀x^β₁`：双对数变换后是线性的。 -/
theorem log_log_linear {b0 b1 x : ℝ} (hb0 : 0 < b0) (hx : 0 < x) :
    Real.log (b0 * x ^ b1) = Real.log b0 + b1 * Real.log x := by
  rw [Real.log_mul (ne_of_gt hb0) (ne_of_gt (Real.rpow_pos_of_pos hx b1)),
    Real.log_rpow hx]

/-- 指数律 `y = β₀e^{β₁x}`：取对数后是线性的。 -/
theorem log_exp_linear {b0 b1 x : ℝ} (hb0 : 0 < b0) :
    Real.log (b0 * Real.exp (b1 * x)) = Real.log b0 + b1 * x := by
  rw [Real.log_mul (ne_of_gt hb0) (Real.exp_ne_zero _), Real.log_exp]

/-- 倒数律 `y = x/(β₀x - β₁)`：两边取倒数后是线性的（`x ≠ 0`，`β₀x - β₁ ≠ 0`）。 -/
theorem reciprocal_linear {b0 b1 x : ℝ} (hx : x ≠ 0) (hden : b0 * x - b1 ≠ 0) :
    1 / (x / (b0 * x - b1)) = b0 - b1 * (1 / x) := by
  have hy : x / (b0 * x - b1) ≠ 0 := div_ne_zero hx hden
  rw [one_div, inv_div]
  field_simp

/-! ### Box–Cox -/

/-- `λ → 0` 时 `(y^λ - 1)/λ → ln y`，即幂变换在 `λ = 0` 处连续地退化为对数变换。 -/
theorem boxCox_tendsto {y : ℝ} (hy : 0 < y) :
    Tendsto (fun lam => (y ^ lam - 1) / lam) (𝓝[≠] 0) (𝓝 (Real.log y)) := by
  have hfun : (fun lam : ℝ => (y ^ lam - 1) / lam)
      = fun lam => lam⁻¹ • (Real.exp (Real.log y * lam) - Real.exp 0) := by
    funext lam
    rw [Real.rpow_def_of_pos hy, Real.exp_zero, smul_eq_mul]
    ring
  have hd : HasDerivAt (fun lam : ℝ => Real.exp (Real.log y * lam)) (Real.log y) 0 := by
    have hid : HasDerivAt (id : ℝ → ℝ) 1 0 := hasDerivAt_id 0
    have hlin : HasDerivAt (fun lam : ℝ => Real.log y * lam) (Real.log y) 0 := by
      simpa using hid.const_mul (Real.log y)
    simpa using hlin.exp
  rw [hfun]
  simpa using hd.tendsto_slope_zero

/-- Box–Cox 变换 `y^(λ) = (y^λ - 1)/(λ·ẏ^(λ-1))`。 -/
noncomputable def boxCox (lam ydot y : ℝ) : ℝ := (y ^ lam - 1) / (lam * ydot ^ (lam - 1))

/-- 它只是 `y^λ` 的仿射变换：只差一个尺度和平移，故不同 `λ` 的残差平方和可比。 -/
theorem boxCox_affine (lam ydot y : ℝ) :
    boxCox lam ydot y
      = (lam * ydot ^ (lam - 1))⁻¹ * y ^ lam - (lam * ydot ^ (lam - 1))⁻¹ := by
  simp only [boxCox, div_eq_mul_inv]
  ring

/-- 剖面对数似然 `L(λ) = -(n/2)·ln SS_Res(λ)`（正态误差）。 -/
noncomputable def boxCoxLogLik (n ssRes : ℝ) : ℝ := -(n / 2) * Real.log ssRes

/-- 最大化 `L(λ)` 等价于最小化 `SS_Res(λ)`。 -/
theorem boxCoxLogLik_le_iff {n s₁ s₂ : ℝ} (hn : 0 < n) (h₁ : 0 < s₁) (h₂ : 0 < s₂) :
    boxCoxLogLik n s₁ ≤ boxCoxLogLik n s₂ ↔ s₂ ≤ s₁ := by
  have hpos : (0 : ℝ) < n / 2 := by linarith
  have key : -(n / 2) * Real.log s₁ ≤ -(n / 2) * Real.log s₂
      ↔ Real.log s₂ ≤ Real.log s₁ := by
    constructor <;> intro h <;> nlinarith [h, hpos]
  simp only [boxCoxLogLik]
  rw [key]
  exact Real.log_le_log_iff h₂ h₁

end Mat314
