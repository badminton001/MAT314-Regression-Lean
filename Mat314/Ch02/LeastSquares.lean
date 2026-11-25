/-
# 最小二乘估计

准则函数的偏导数、正规方程、配方恒等式，以及最小点的存在与唯一性。
-/
import Mat314.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Mat314

open Finset

variable {n : ℕ}

/-- 最小二乘准则函数 `S(β₀,β₁) = ∑ᵢ (yᵢ - β₀ - β₁xᵢ)²`。 -/
noncomputable def S (x y : Fin n → ℝ) (b0 b1 : ℝ) : ℝ := ∑ i, (y i - b0 - b1 * x i) ^ 2

/-! ### 一阶条件

先给出偏导数公式，一阶条件随即化归为正规方程。
-/

/-- `∂S/∂β₀ = -2∑ᵢ (yᵢ - β₀ - β₁xᵢ)`。 -/
lemma hasDerivAt_S_beta0 (x y : Fin n → ℝ) (b0 b1 : ℝ) :
    HasDerivAt (fun t : ℝ => S x y t b1) (-2 * ∑ i, (y i - b0 - b1 * x i)) b0 := by
  have hbase : ∀ i : Fin n, HasDerivAt (fun t : ℝ => y i - t - b1 * x i) (-1) b0 := by
    intro i
    have h1 : HasDerivAt (fun t : ℝ => (-1 : ℝ) * t) (-1) b0 := by
      simpa using HasDerivAt.const_mul (-1) (hasDerivAt_id (x := b0))
    have h2 : HasDerivAt (fun t : ℝ => (y i - b1 * x i) + (-1) * t) (-1) b0 :=
      HasDerivAt.const_add (y i - b1 * x i) h1
    convert h2 using 1
    funext t
    ring
  have hsq : ∀ i : Fin n, HasDerivAt (fun t : ℝ => (y i - t - b1 * x i) ^ 2)
      (2 * (y i - b0 - b1 * x i) * (-1)) b0 := by
    intro i
    have h := (hbase i).mul (hbase i)
    convert h using 1
    · funext t
      simp only [Pi.mul_apply]
      ring
    · ring
  have hfun : (∑ i : Fin n, (fun t : ℝ => (y i - t - b1 * x i) ^ 2))
      = fun t => ∑ i, (y i - t - b1 * x i) ^ 2 := by
    funext t
    rw [Finset.sum_apply]
  have hsum : HasDerivAt (fun t : ℝ => ∑ i : Fin n, (y i - t - b1 * x i) ^ 2)
      (∑ i : Fin n, 2 * (y i - b0 - b1 * x i) * (-1)) b0 := by
    have h := HasDerivAt.sum (u := Finset.univ)
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hsq i)
    rw [hfun] at h
    exact h
  have hval : (∑ i : Fin n, 2 * (y i - b0 - b1 * x i) * (-1))
      = -2 * ∑ i, (y i - b0 - b1 * x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hval] at hsum
  simpa only [S] using hsum

/-- `∂S/∂β₁ = -2∑ᵢ xᵢ(yᵢ - β₀ - β₁xᵢ)`。 -/
lemma hasDerivAt_S_beta1 (x y : Fin n → ℝ) (b0 b1 : ℝ) :
    HasDerivAt (fun t : ℝ => S x y b0 t) (-2 * ∑ i, x i * (y i - b0 - b1 * x i)) b1 := by
  have hbase : ∀ i : Fin n, HasDerivAt (fun t : ℝ => y i - b0 - t * x i) (-x i) b1 := by
    intro i
    have h1 : HasDerivAt (fun t : ℝ => t * (-x i)) (-x i) b1 := by
      simpa using HasDerivAt.mul_const (hasDerivAt_id (x := b1)) (-x i)
    have h2 : HasDerivAt (fun t : ℝ => (y i - b0) + t * (-x i)) (-x i) b1 :=
      HasDerivAt.const_add (y i - b0) h1
    convert h2 using 1
    funext t
    ring
  have hsq : ∀ i : Fin n, HasDerivAt (fun t : ℝ => (y i - b0 - t * x i) ^ 2)
      (2 * (y i - b0 - b1 * x i) * (-x i)) b1 := by
    intro i
    have h := (hbase i).mul (hbase i)
    convert h using 1
    · funext t
      simp only [Pi.mul_apply]
      ring
    · ring
  have hfun : (∑ i : Fin n, (fun t : ℝ => (y i - b0 - t * x i) ^ 2))
      = fun t => ∑ i, (y i - b0 - t * x i) ^ 2 := by
    funext t
    rw [Finset.sum_apply]
  have hsum : HasDerivAt (fun t : ℝ => ∑ i : Fin n, (y i - b0 - t * x i) ^ 2)
      (∑ i : Fin n, 2 * (y i - b0 - b1 * x i) * (-x i)) b1 := by
    have h := HasDerivAt.sum (u := Finset.univ)
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hsq i)
    rw [hfun] at h
    exact h
  have hval : (∑ i : Fin n, 2 * (y i - b0 - b1 * x i) * (-x i))
      = -2 * ∑ i, x i * (y i - b0 - b1 * x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hval] at hsum
  simpa only [S] using hsum

/-! ### 正规方程 -/

/-- 正规方程 ①：`∑ᵢ eᵢ = 0`。 -/
lemma sum_resid_eq_zero (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) : ∑ i, resid x y i = 0 := by
  have h : ∑ i, resid x y i
      = ∑ i, ((y i - ybar y) - beta1Hat x y * (x i - xbar x)) :=
    Finset.sum_congr rfl fun i _ => resid_eq x y i
  rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sub_ybar y hn, sum_sub_xbar x hn]
  ring

/-- 正规方程 ②：`∑ᵢ xᵢeᵢ = 0`。 -/
lemma sum_x_resid_eq_zero (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    ∑ i, x i * resid x y i = 0 := by
  have hterm : ∀ i : Fin n, x i * resid x y i
      = x i * (y i - ybar y) - beta1Hat x y * (x i * (x i - xbar x)) := by
    intro i; rw [resid_eq]; ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_x_mul_sub_ybar x y hn, ← Sxx_eq_sum_mul_sub x hn, beta1Hat_mul_Sxx x y hS, sub_self]

/-! ### 配方：`S` 的增量只依赖偏离量 -/

/-- `∑ᵢ (u + v xᵢ)² = n u² + 2uv ∑xᵢ + v² ∑xᵢ²`。 -/
lemma sum_sq_linear (x : Fin n → ℝ) (u v : ℝ) :
    ∑ i, (u + v * x i) ^ 2
      = (n : ℝ) * u ^ 2 + 2 * u * v * (∑ i, x i) + v ^ 2 * (∑ i, x i ^ 2) := by
  have hterm : ∀ i : Fin n, (u + v * x i) ^ 2 = u ^ 2 + 2 * u * v * x i + v ^ 2 * x i ^ 2 := by
    intro i; ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_const_real]

/-- 配方：`∑ᵢ (u + v xᵢ)² = n(u + v x̄)² + Sₓₓ v²`。 -/
lemma sum_sq_centered (x : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (u v : ℝ) :
    ∑ i, (u + v * x i) ^ 2 = (n : ℝ) * (u + v * xbar x) ^ 2 + Sxx x * v ^ 2 := by
  rw [sum_sq_linear, Sxx_eq x hn, xbar]
  field_simp
  ring

/-- 核心恒等式：`S(b) - S(β̂) = ∑ᵢ (u + v xᵢ)²`，`u = b₀ - β̂₀`、`v = b₁ - β̂₁`。

正规方程保证交叉项 `∑eᵢ(u + v xᵢ)` 消失，故增量恰为偏离量的平方和。 -/
lemma S_delta (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) (b0 b1 : ℝ) :
    S x y b0 b1 = S x y (beta0Hat x y) (beta1Hat x y)
      + ∑ i, ((b0 - beta0Hat x y) + (b1 - beta1Hat x y) * x i) ^ 2 := by
  have hpt : ∀ i : Fin n, y i - b0 - b1 * x i
      = resid x y i - ((b0 - beta0Hat x y) + (b1 - beta1Hat x y) * x i) := by
    intro i; simp only [resid, fitted]; ring
  have hcross : ∑ i, resid x y i * ((b0 - beta0Hat x y) + (b1 - beta1Hat x y) * x i) = 0 := by
    have h1 : ∑ i, resid x y i * ((b0 - beta0Hat x y) + (b1 - beta1Hat x y) * x i)
        = (b0 - beta0Hat x y) * ∑ i, resid x y i
          + (b1 - beta1Hat x y) * ∑ i, x i * resid x y i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, sum_resid_eq_zero x y hn, sum_x_resid_eq_zero x y hn hS,
      mul_zero, mul_zero, add_zero]
  have hSS : S x y (beta0Hat x y) (beta1Hat x y) = ∑ i, resid x y i ^ 2 := by
    rw [S]
    exact Finset.sum_congr rfl fun i _ => by simp only [resid, fitted]; ring
  calc S x y b0 b1
      = ∑ i, (resid x y i - ((b0 - beta0Hat x y) + (b1 - beta1Hat x y) * x i)) ^ 2 := by
        rw [S]; exact Finset.sum_congr rfl fun i _ => by rw [hpt i]
    _ = ∑ i, resid x y i ^ 2
          + ∑ i, ((b0 - beta0Hat x y) + (b1 - beta1Hat x y) * x i) ^ 2 := by
        have hexp : ∀ i : Fin n,
            (resid x y i - ((b0 - beta0Hat x y) + (b1 - beta1Hat x y) * x i)) ^ 2
              = resid x y i ^ 2
                - 2 * (resid x y i * ((b0 - beta0Hat x y) + (b1 - beta1Hat x y) * x i))
                + ((b0 - beta0Hat x y) + (b1 - beta1Hat x y) * x i) ^ 2 := by
          intro i; ring
        rw [Finset.sum_congr rfl fun i _ => hexp i, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, hcross, mul_zero, sub_zero]
    _ = S x y (beta0Hat x y) (beta1Hat x y)
          + ∑ i, ((b0 - beta0Hat x y) + (b1 - beta1Hat x y) * x i) ^ 2 := by
        rw [hSS]

/-! ### 最小性与唯一性 -/

/-- `β̂` 是最小点。 -/
lemma S_min (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : 0 < Sxx x) (b0 b1 : ℝ) :
    S x y (beta0Hat x y) (beta1Hat x y) ≤ S x y b0 b1 := by
  rw [S_delta x y hn (ne_of_gt hS) b0 b1]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- 最小点是唯一的（这正是"最小二乘估计量"存在且唯一）。 -/
lemma S_eq_iff (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : 0 < Sxx x) (b0 b1 : ℝ) :
    S x y b0 b1 = S x y (beta0Hat x y) (beta1Hat x y) ↔
      b0 = beta0Hat x y ∧ b1 = beta1Hat x y := by
  have hdelta := S_delta x y hn (ne_of_gt hS) b0 b1
  have hshift : ∑ i, ((b0 - beta0Hat x y) + (b1 - beta1Hat x y) * x i) ^ 2
      = (n : ℝ) * ((b0 - beta0Hat x y) + (b1 - beta1Hat x y) * xbar x) ^ 2
        + Sxx x * (b1 - beta1Hat x y) ^ 2 :=
    sum_sq_centered x hn _ _
  constructor
  · intro h
    have hT : ∑ i, ((b0 - beta0Hat x y) + (b1 - beta1Hat x y) * x i) ^ 2 = 0 := by
      rw [hdelta] at h
      linarith
    rw [hshift] at hT
    have h2 : 0 ≤ (n : ℝ) * ((b0 - beta0Hat x y) + (b1 - beta1Hat x y) * xbar x) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
    have h1 : 0 ≤ Sxx x * (b1 - beta1Hat x y) ^ 2 := mul_nonneg (le_of_lt hS) (sq_nonneg _)
    obtain ⟨hN, hD⟩ := (add_eq_zero_iff_of_nonneg h2 h1).mp hT
    have hv : b1 - beta1Hat x y = 0 := by
      rcases mul_eq_zero.mp hD with h' | h'
      · exact absurd h' (ne_of_gt hS)
      · exact sq_eq_zero_iff.mp h'
    have hu : (b0 - beta0Hat x y) + (b1 - beta1Hat x y) * xbar x = 0 := by
      rcases mul_eq_zero.mp hN with h' | h'
      · exact absurd h' hn
      · exact sq_eq_zero_iff.mp h'
    rw [hv, zero_mul, add_zero] at hu
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    simp

end Mat314
