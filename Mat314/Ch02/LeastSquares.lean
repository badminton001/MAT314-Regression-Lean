import Mat314.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# 最小二乘估计

最小二乘准则函数的偏导数、正规方程、配方恒等式，以及最小点的存在与唯一性。
-/

namespace Mat314

open Finset

variable {n : ℕ}

/-- 最小二乘准则函数 `S(β₀, β₁) = ∑ᵢ (yᵢ - β₀ - β₁xᵢ)²`。 -/
noncomputable def S (x y : Fin n → ℝ) (b0 b1 : ℝ) : ℝ := ∑ i, (y i - b0 - b1 * x i) ^ 2

/-! ### 一阶条件 -/

/-- `∂S/∂β₀ = -2∑ᵢ (yᵢ - β₀ - β₁xᵢ)`。 -/
theorem hasDerivAt_S_beta0 (x y : Fin n → ℝ) (b0 b1 : ℝ) :
    HasDerivAt (fun t : ℝ => S x y t b1) (-2 * ∑ i, (y i - b0 - b1 * x i)) b0 := by
  have hsq : ∀ i : Fin n, HasDerivAt (fun t : ℝ => (y i - t - b1 * x i) ^ 2)
      (2 * (y i - b0 - b1 * x i) * (-1)) b0 := by
    intro i
    have hlin : HasDerivAt (fun t : ℝ => y i - t - b1 * x i) (-1) b0 := by
      have h1 : HasDerivAt (fun t : ℝ => (y i - b1 * x i) + (-1 : ℝ) * t) (-1) b0 := by
        simpa using ((hasDerivAt_id b0).const_mul (-1 : ℝ)).const_add (y i - b1 * x i)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)
    simpa [pow_one] using hlin.fun_pow 2
  have hsum : HasDerivAt (fun t : ℝ => ∑ i : Fin n, (y i - t - b1 * x i) ^ 2)
      (∑ i : Fin n, 2 * (y i - b0 - b1 * x i) * (-1)) b0 :=
    HasDerivAt.fun_sum fun i _ => hsq i
  have hval : (∑ i : Fin n, 2 * (y i - b0 - b1 * x i) * (-1))
      = -2 * ∑ i, (y i - b0 - b1 * x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hval] at hsum
  simpa only [S] using hsum

/-- `∂S/∂β₁ = -2∑ᵢ xᵢ(yᵢ - β₀ - β₁xᵢ)`。 -/
theorem hasDerivAt_S_beta1 (x y : Fin n → ℝ) (b0 b1 : ℝ) :
    HasDerivAt (fun t : ℝ => S x y b0 t) (-2 * ∑ i, x i * (y i - b0 - b1 * x i)) b1 := by
  have hsq : ∀ i : Fin n, HasDerivAt (fun t : ℝ => (y i - b0 - t * x i) ^ 2)
      (2 * (y i - b0 - b1 * x i) * (-x i)) b1 := by
    intro i
    have hlin : HasDerivAt (fun t : ℝ => y i - b0 - t * x i) (-x i) b1 := by
      have h1 : HasDerivAt (fun t : ℝ => (y i - b0) + t * (-x i)) (-x i) b1 := by
        simpa using ((hasDerivAt_id b1).mul_const (-x i)).const_add (y i - b0)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)
    simpa [pow_one] using hlin.fun_pow 2
  have hsum : HasDerivAt (fun t : ℝ => ∑ i : Fin n, (y i - b0 - t * x i) ^ 2)
      (∑ i : Fin n, 2 * (y i - b0 - b1 * x i) * (-x i)) b1 :=
    HasDerivAt.fun_sum fun i _ => hsq i
  have hval : (∑ i : Fin n, 2 * (y i - b0 - b1 * x i) * (-x i))
      = -2 * ∑ i, x i * (y i - b0 - b1 * x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hval] at hsum
  simpa only [S] using hsum

/-! ### 正规方程 -/

/-- 正规方程：`∑ᵢ eᵢ = 0`。 -/
theorem sum_resid_eq_zero (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) : ∑ i, resid x y i = 0 := by
  have h : ∑ i, resid x y i = ∑ i, ((y i - ybar y) - beta1Hat x y * (x i - xbar x)) :=
    Finset.sum_congr rfl fun i _ => resid_eq x y i
  rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sub_xbar y hn, sum_sub_xbar x hn]
  ring

/-- 正规方程：`∑ᵢ xᵢeᵢ = 0`。 -/
theorem sum_x_resid_eq_zero (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) :
    ∑ i, x i * resid x y i = 0 := by
  have h : ∑ i, x i * resid x y i
      = ∑ i, (x i * (y i - ybar y) - beta1Hat x y * (x i * (x i - xbar x))) :=
    Finset.sum_congr rfl fun i _ => by rw [resid_eq]; ring
  rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_x_mul_sub_ybar x y hn,
    ← Sxx_eq_sum_mul_sub x hn, beta1Hat_mul_Sxx x y hS, sub_self]

/-! ### 配方恒等式 -/

/-- `∑ᵢ (u + vxᵢ)² = n u² + 2uv ∑ᵢ xᵢ + v² ∑ᵢ xᵢ²`。 -/
lemma sum_sq_linear (x : Fin n → ℝ) (u v : ℝ) :
    ∑ i, (u + v * x i) ^ 2
      = (n : ℝ) * u ^ 2 + 2 * u * v * (∑ i, x i) + v ^ 2 * (∑ i, x i ^ 2) := by
  have h : ∑ i, (u + v * x i) ^ 2 = ∑ i, (u ^ 2 + 2 * u * v * x i + v ^ 2 * x i ^ 2) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_const_real]

/-- 配方恒等式：`∑ᵢ (u + vxᵢ)² = n(u + vx̄)² + Sₓₓv²`。 -/
theorem sum_sq_centered (x : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (u v : ℝ) :
    ∑ i, (u + v * x i) ^ 2 = (n : ℝ) * (u + v * xbar x) ^ 2 + Sxx x * v ^ 2 := by
  rw [sum_sq_linear, Sxx_eq x hn, xbar]
  field_simp
  ring

/-- 准则函数的增量分解：`S(b) - S(β̂) = ∑ᵢ (u + vxᵢ)²`，其中 `u = b₀ - β̂₀`、`v = b₁ - β̂₁`。 -/
theorem S_delta (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) (b0 b1 : ℝ) :
    S x y b0 b1 = S x y (beta0Hat x y) (beta1Hat x y)
      + ∑ i, ((b0 - beta0Hat x y) + (b1 - beta1Hat x y) * x i) ^ 2 := by
  set u := b0 - beta0Hat x y
  set v := b1 - beta1Hat x y
  have hcross : ∑ i, resid x y i * (u + v * x i) = 0 := by
    have h1 : ∑ i, resid x y i * (u + v * x i)
        = u * ∑ i, resid x y i + v * ∑ i, x i * resid x y i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, sum_resid_eq_zero x y hn, sum_x_resid_eq_zero x y hn hS, mul_zero, mul_zero, add_zero]
  have hSS : S x y (beta0Hat x y) (beta1Hat x y) = ∑ i, resid x y i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by simp only [resid, fitted]; ring
  have hexp : S x y b0 b1
      = ∑ i, (resid x y i ^ 2 - 2 * (resid x y i * (u + v * x i)) + (u + v * x i) ^ 2) :=
    Finset.sum_congr rfl fun i _ => by simp only [resid, fitted, u, v]; ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross, mul_zero,
    sub_zero, hSS]

/-! ### 最小性与唯一性 -/

/-- `β̂` 使最小二乘准则函数达到最小。 -/
theorem S_min (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : Sxx x ≠ 0) (b0 b1 : ℝ) :
    S x y (beta0Hat x y) (beta1Hat x y) ≤ S x y b0 b1 := by
  rw [S_delta x y hn hS b0 b1]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- 最小二乘最小点唯一：`S(b₀, b₁) = S(β̂₀, β̂₁) ↔ b₀ = β̂₀ ∧ b₁ = β̂₁`。 -/
theorem S_eq_iff (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) (hS : 0 < Sxx x) (b0 b1 : ℝ) :
    S x y b0 b1 = S x y (beta0Hat x y) (beta1Hat x y) ↔
      b0 = beta0Hat x y ∧ b1 = beta1Hat x y := by
  have hdelta := S_delta x y hn (ne_of_gt hS) b0 b1
  have hshift := sum_sq_centered x hn (b0 - beta0Hat x y) (b1 - beta1Hat x y)
  constructor
  · intro h
    have hT : (n : ℝ) * ((b0 - beta0Hat x y) + (b1 - beta1Hat x y) * xbar x) ^ 2
        + Sxx x * (b1 - beta1Hat x y) ^ 2 = 0 := by linarith
    have hN0 : 0 ≤ (n : ℝ) * ((b0 - beta0Hat x y) + (b1 - beta1Hat x y) * xbar x) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
    have hD0 : 0 ≤ Sxx x * (b1 - beta1Hat x y) ^ 2 := mul_nonneg (le_of_lt hS) (sq_nonneg _)
    obtain ⟨hN, hD⟩ := (add_eq_zero_iff_of_nonneg hN0 hD0).mp hT
    have hv : b1 - beta1Hat x y = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hD).resolve_left (ne_of_gt hS))
    have hu : (b0 - beta0Hat x y) + (b1 - beta1Hat x y) * xbar x = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hN).resolve_left hn)
    rw [hv, zero_mul, add_zero] at hu
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end Mat314
