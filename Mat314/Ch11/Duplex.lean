import Mat314.Ch09.Collinearity

/-!
# DUPLEX 数据拆分：标准化、正交化与估计精度

DUPLEX 算法中的单位长度标准化与 Cholesky 正交化（`Z′Z = T′T` 且 `T` 可逆时，
`W = ZT⁻¹` 满足 `W′W = I`），以及数据拆分对校正平方和 `Sₓₓ`、斜率估计方差与
等分样本残差自由度的影响。
-/

namespace Mat314

open Matrix
open scoped Matrix

/-! ### 标准化与正交化 -/

section Orthonormalize

variable {n k : ℕ}

/-- 标准化矩阵的列均值为零：`∑ᵢ (wMat X)ᵢⱼ = 0`。 -/
theorem sum_wMat (X : Matrix (Fin n) (Fin k) ℝ) (hX : ∀ j, 0 < Sxx fun t => X t j) (j : Fin k) :
    ∑ i, wMat X i j = 0 := by
  simp only [wMat, Matrix.of_apply]
  exact sum_wScale (fun t => X t j) (hX j)

/-- 标准化矩阵的列长为 `1`：`∑ᵢ (wMat X)ᵢⱼ² = 1`。 -/
theorem sum_sq_wMat (X : Matrix (Fin n) (Fin k) ℝ) (hX : ∀ j, 0 < Sxx fun t => X t j)
    (j : Fin k) :
    ∑ i, (wMat X i j) ^ 2 = 1 := by
  simp only [wMat, Matrix.of_apply]
  exact sum_wScale_sq (fun t => X t j) (hX j)

/-- 正交化：若 `Z′Z = T′T` 且 `T` 可逆，则 `W = ZT⁻¹` 满足 `W′W = I`。 -/
theorem gram_orthonormalize (Z : Matrix (Fin n) (Fin k) ℝ) (T : Matrix (Fin k) (Fin k) ℝ)
    (hT : IsUnit T.det) (h : Zᵀ * Z = Tᵀ * T) :
    (Z * T⁻¹)ᵀ * (Z * T⁻¹) = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc ((T⁻¹)ᵀ) Zᵀ (Z * T⁻¹),
    ← Matrix.mul_assoc Zᵀ Z T⁻¹, h, Matrix.mul_assoc Tᵀ T T⁻¹,
    mul_nonsing_inv (A := T) hT, Matrix.mul_one,
    ← Matrix.transpose_mul, mul_nonsing_inv (A := T) hT, Matrix.transpose_one]

/-- 正交化后第 `j`、`l` 列的内积为 `δⱼₗ`。 -/
theorem dot_orthonormalize (Z : Matrix (Fin n) (Fin k) ℝ) (T : Matrix (Fin k) (Fin k) ℝ)
    (hT : IsUnit T.det) (h : Zᵀ * Z = Tᵀ * T) (j l : Fin k) :
    ∑ i, (Z * T⁻¹) i j * (Z * T⁻¹) i l = if j = l then 1 else 0 := by
  rw [← Matrix.one_apply, ← gram_orthonormalize Z T hT h, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]

/-- 正交化后每一列长度为 `1`：`∑ᵢ wᵢⱼ² = 1`。 -/
theorem sum_sq_orthonormalize (Z : Matrix (Fin n) (Fin k) ℝ) (T : Matrix (Fin k) (Fin k) ℝ)
    (hT : IsUnit T.det) (h : Zᵀ * Z = Tᵀ * T) (j : Fin k) :
    ∑ i, (Z * T⁻¹) i j ^ 2 = 1 := by
  simpa [sq] using dot_orthonormalize Z T hT h j j

/-- 正交化后不同列正交：`j ≠ l` 时 `∑ᵢ wᵢⱼwᵢₗ = 0`。 -/
theorem sum_mul_orthonormalize (Z : Matrix (Fin n) (Fin k) ℝ) (T : Matrix (Fin k) (Fin k) ℝ)
    (hT : IsUnit T.det) (h : Zᵀ * Z = Tᵀ * T) {j l : Fin k} (hjl : j ≠ l) :
    ∑ i, (Z * T⁻¹) i j * (Z * T⁻¹) i l = 0 := by
  simp [dot_orthonormalize Z T hT h j l, hjl]

end Orthonormalize

/-! ### 数据拆分与估计精度 -/

section Split

variable {n : ℕ}

/-- 子集上的样本均值：`x̄_s = (∑_{i∈s} xᵢ) / |s|`。 -/
noncomputable def xbarOn (x : Fin n → ℝ) (s : Finset (Fin n)) : ℝ :=
  (∑ i ∈ s, x i) / (s.card : ℝ)

/-- 子集上的校正平方和：`Sₓₓ(s) = ∑_{i∈s} (xᵢ - x̄_s)²`。 -/
noncomputable def SxxOn (x : Fin n → ℝ) (s : Finset (Fin n)) : ℝ :=
  ∑ i ∈ s, (x i - xbarOn x s) ^ 2

/-- 子集上离差之和为零：`∑_{i∈s} (xᵢ - x̄_s) = 0`。 -/
lemma sum_sub_xbarOn (x : Fin n → ℝ) (s : Finset (Fin n)) (hs : (s.card : ℝ) ≠ 0) :
    ∑ i ∈ s, (x i - xbarOn x s) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, xbarOn]
  field_simp
  ring

/-- 子集上的平方和分解：`∑_{i∈s} (xᵢ - c)² = Sₓₓ(s) + |s|(x̄_s - c)²`。 -/
lemma sum_sq_sub_xbarOn (x : Fin n → ℝ) (s : Finset (Fin n)) (hs : (s.card : ℝ) ≠ 0) (c : ℝ) :
    ∑ i ∈ s, (x i - c) ^ 2 = SxxOn x s + (s.card : ℝ) * (xbarOn x s - c) ^ 2 := by
  have hexp : ∑ i ∈ s, (x i - c) ^ 2
      = ∑ i ∈ s, ((x i - xbarOn x s) ^ 2
          + 2 * (xbarOn x s - c) * (x i - xbarOn x s)
          + (xbarOn x s - c) ^ 2) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_sub_xbarOn x s hs, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul, SxxOn]

/-- 非空子集上的校正平方和不超过全样本校正平方和：`Sₓₓ(s) ≤ Sₓₓ`。 -/
theorem SxxOn_le_Sxx (x : Fin n → ℝ) (s : Finset (Fin n)) (hs : s.Nonempty) :
    SxxOn x s ≤ Sxx x := by
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have h1 : SxxOn x s ≤ ∑ i ∈ s, (x i - xbar x) ^ 2 := by
    rw [sum_sq_sub_xbarOn x s hcard (xbar x)]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have h2 : ∑ i ∈ s, (x i - xbar x) ^ 2 ≤ Sxx x := by
    simpa [Sxx] using Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => sq_nonneg (x i - xbar x))
  exact h1.trans h2

/-- 数据拆分增大斜率估计量的方差：`σ² / Sₓₓ ≤ σ² / Sₓₓ(s)`。 -/
theorem var_split_ge (x : Fin n → ℝ) (s : Finset (Fin n)) (hs : s.Nonempty)
    (σ2 : ℝ) (hσ : 0 ≤ σ2) (hpos : 0 < SxxOn x s) :
    σ2 / Sxx x ≤ σ2 / SxxOn x s :=
  div_le_div_of_nonneg_left hσ hpos (SxxOn_le_Sxx x s hs)

/-- 等分样本时 `n ≥ 2p + 25` 保证估计样本至少保留 `12` 个残差自由度：`p + 12 ≤ n / 2`。 -/
theorem split_half_df (n p : ℕ) (h : 2 * p + 25 ≤ n) : p + 12 ≤ n / 2 := by
  omega

end Split

end Mat314
