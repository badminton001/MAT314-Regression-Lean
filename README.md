# MAT314-Regression-Lean

MAT314 回归分析讲义的 Lean 4 形式化。每条证明对应一条定理，定理名即结论。

## 构建

```powershell
cd D:\lean4\projects\mat314-regression-lean
lake build                              # 全量构建
lake env lean Mat314\Ch02\Anova.lean    # 单文件检查
```

依赖与 `D:\lean4\packages` 中的 Mathlib 共享，`lake-manifest.json` 已固定版本，无需 `lake update`。

## 结构

```
Mat314.lean                 汇总 import
Mat314/
├── Basic.lean              均值、校正平方和、最小二乘估计量、拟合值、残差、求和恒等式
├── Ch02/
│   ├── LeastSquares.lean   准则函数、正规方程、配方、最小点唯一性
│   ├── Residuals.lean      残差的正交性
│   ├── Anova.lean          平方和分解、SS_R = β̂₁Sₓᵧ、R²
│   ├── FTest.lean          t₀² = F₀
│   ├── NoIntercept.lean    过原点回归
│   ├── Correlation.lean    相关系数
│   ├── Moments.lean        无偏性、方差、协方差、Gauss–Markov
│   ├── MaxLikelihood.lean  对数似然的一阶条件
│   └── SigmaSq.lean        残差均方的无偏性
└── Ch03/
    ├── Matrix.lean         矩阵形式的估计量、帽子矩阵、平方和分解
    └── Moments.lean        无偏性、协方差矩阵
```

## Chapter 2 · 简单线性回归

| 定理 | 内容 | 文件 |
|---|---|---|
| `S` | 准则函数 `∑(yᵢ - β₀ - β₁xᵢ)²` | LeastSquares |
| `hasDerivAt_S_beta0` | `∂S/∂β₀ = -2∑eᵢ` | LeastSquares |
| `hasDerivAt_S_beta1` | `∂S/∂β₁ = -2∑xᵢeᵢ` | LeastSquares |
| `sum_resid_eq_zero` | `∑eᵢ = 0` | LeastSquares |
| `sum_x_resid_eq_zero` | `∑xᵢeᵢ = 0` | LeastSquares |
| `S_delta` | `S(b) - S(β̂) = ∑(u + vxᵢ)²` | LeastSquares |
| `sum_sq_centered` | `∑(u + vxᵢ)² = n(u + vx̄)² + Sₓₓv²` | LeastSquares |
| `S_min` | `β̂` 是最小点 | LeastSquares |
| `S_eq_iff` | 最小点唯一 | LeastSquares |
| `Sxx_eq'` | `Sₓₓ = ∑xᵢ² - (∑xᵢ)²/n` | Basic |
| `Sxy_eq'` | `Sₓᵧ = ∑xᵢyᵢ - (∑xᵢ)(∑yᵢ)/n` | Basic |
| `beta1Hat_eq_sum` | `β̂₁ = ∑cᵢyᵢ` | Basic |
| `sum_y_eq_sum_fitted` | `∑ŷᵢ = ∑yᵢ` | Residuals |
| `beta0Hat_add_beta1Hat_mul_xbar` | `ȳ = β̂₀ + β̂₁x̄` | Residuals |
| `sum_fitted_mul_resid` | `∑ŷᵢeᵢ = 0` | Residuals |
| `anova_decomp` | `SS_T = SS_Res + SS_R` | Anova |
| `SSR_eq` | `SS_R = β̂₁Sₓᵧ` | Anova |
| `R2_eq` | `R² = 1 - SS_Res/SS_T` | Anova |
| `R2_bounds` | `0 ≤ R² ≤ 1` | Anova |
| `t0_sq_eq_F0` | `t₀² = F₀` | FTest |
| `beta1Hat0` | 无截距斜率 `∑xᵢyᵢ/∑xᵢ²` | NoIntercept |
| `anova_no_intercept` | `∑yᵢ² = ∑ŷᵢ² + SS_Res` | NoIntercept |
| `exists_sum_resid0_pos` | 无截距时 `∑eᵢ ≠ 0` | NoIntercept |
| `exists_R0sq_neg` | 无截距时 `R₀²` 可为负 | NoIntercept |
| `r_sq_eq_R2` | `r² = R²` | Correlation |
| `beta1Hat_eq_r_mul_sqrt` | `β̂₁ = r√(Sᵧᵧ/Sₓₓ)` | Correlation |
| `E_beta1Hat` | `E[β̂₁] = β₁` | Moments |
| `Var_beta1Hat` | `Var[β̂₁] = σ²/Sₓₓ` | Moments |
| `E_beta0Hat` | `E[β̂₀] = β₀` | Moments |
| `Var_beta0Hat` | `Var[β̂₀] = σ²(1/n + x̄²/Sₓₓ)` | Moments |
| `cov_ybar_beta1Hat` | `Cov[ȳ,β̂₁] = 0` | Moments |
| `cov_beta0Hat_beta1Hat` | `Cov[β̂₀,β̂₁] = -σ²x̄/Sₓₓ` | Moments |
| `gauss_markov` | `β̂₁` 在线性无偏估计中方差最小 | Moments |
| `logLik` | 对数似然 | MaxLikelihood |
| `hasDerivAt_logLik_beta0` | `∂ℓ/∂β₀` | MaxLikelihood |
| `hasDerivAt_logLik_beta1` | `∂ℓ/∂β₁` | MaxLikelihood |
| `hasDerivAt_logLik_sigma2` | `∂ℓ/∂σ² = (S - nσ²)/(2σ⁴)` | MaxLikelihood |
| `logLik_crit_at_ls` | 一阶条件回到正规方程 | MaxLikelihood |
| `logLik_crit_sigma2` | `∂ℓ/∂σ² = 0 ↔ σ̂² = S/n` | MaxLikelihood |
| `E_SSRes` | `E[SS_Res] = (n-2)σ²` | SigmaSq |
| `E_MSRes` | `E[MS_Res] = σ²` | SigmaSq |
| `E_mle_sigma2` | `E[σ̂²] = (n-2)/n · σ²` | SigmaSq |

## Chapter 3 · 多元线性回归

| 定理 | 内容 | 文件 |
|---|---|---|
| `SSE` | 准则函数 `(y - Xβ)′(y - Xβ)` | Matrix |
| `betaHat` | `β̂ = (X′X)⁻¹X′y` | Matrix |
| `fittedVec / residVec` | `ŷ = Xβ̂`、`e = y - ŷ` | Matrix |
| `hatMat / residMat` | `H = X(X′X)⁻¹X′`、`M = I - H` | Matrix |
| `normal_equation` | `X′Xβ̂ = X′y` | Matrix |
| `fitted_eq_hatMat` | `ŷ = Hy` | Matrix |
| `resid_eq_residMat` | `e = My` | Matrix |
| `transpose_mulVec_resid` | `X′e = 0` | Matrix |
| `hatMat_transpose` | `H′ = H` | Matrix |
| `hatMat_mul_self` | `H² = H` | Matrix |
| `residMat_mul_self` | `M² = M` | Matrix |
| `residMat_mul_hatMat` | `MH = 0` | Matrix |
| `hatMat_trace` | `tr H = p` | Matrix |
| `residMat_trace` | `tr M = n - p` | Matrix |
| `hatMat_diag` | `hᵢᵢ = xᵢ′(X′X)⁻¹xᵢ` | Matrix |
| `residVec_dot_fitted` | `e′ŷ = 0` | Matrix |
| `SSE_betaHat` | `SS_Res = y′y - β̂′X′y` | Matrix |
| `residVec_dot_y` | `e′y = e′e` | Matrix |
| `SSE_decomp` | `S(β) = S(β̂) + ‖X(β - β̂)‖²` | Matrix |
| `SSE_min` | `β̂` 使残差平方和最小 | Matrix |
| `SSE_eq_iff` | 最小点唯一（拟合值相同） | Matrix |
| `sum_coef_mul_mean` | `∑ₖ cⱼₖ(Xβ)ₖ = βⱼ` | Moments |
| `sum_coef_mul` | `∑ₖ cⱼₖcₗₖ = ((X′X)⁻¹)ⱼₗ` | Moments |
| `covariance_linComb` | 两个线性组合的协方差 | Moments |
| `E_betaHat` | `E[β̂ⱼ] = βⱼ` | Moments |
| `Cov_betaHat` | `Cov[β̂ⱼ, β̂ₗ] = σ²((X′X)⁻¹)ⱼₗ` | Moments |
| `Var_betaHat` | `Var[β̂ⱼ] = σ²((X′X)⁻¹)ⱼⱼ` | Moments |

106 条定理与引理，`lake build` 通过，无 `sorry`。
