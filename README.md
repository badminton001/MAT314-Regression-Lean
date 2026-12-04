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
├── Ch03/
│   ├── Matrix.lean         矩阵形式的估计量、帽子矩阵、平方和分解
│   └── Moments.lean        无偏性、协方差矩阵
├── Ch04/
│   ├── Residuals.lean      残差的均值、方差、协方差、残差不独立
│   └── Press.lean          杠杆值范围、PRESS 残差、PRESS 统计量
├── Ch05/
│   ├── Transform.lean      可线性化函数、Box–Cox 变换与似然
│   └── Weighted.lean       广义/加权最小二乘、加权残差平方和
└── Ch08/
    ├── Indicator.lean      指示变量编码、交互模型、分配编码
    └── Anova.lean          方差分析的回归提法、设计矩阵满秩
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

## Chapter 4 · 模型适合性诊断

| 定理 | 内容 | 文件 |
|---|---|---|
| `residMat_transpose` | `M′ = M` | Residuals |
| `hatMat_mul_X / residMat_mul_X` | `HX = X`、`MX = 0` | Residuals |
| `resid_sum_eq_zero` | 含截距时 `∑eᵢ = 0` | Residuals |
| `residMatRV` | 残差 `eᵢ` 视为观测的线性组合 | Residuals |
| `E_resid` | `E[eᵢ] = 0` | Residuals |
| `Cov_resid` | `Cov[eᵢ, eⱼ] = σ²Mᵢⱼ` | Residuals |
| `Var_resid` | `Var[eᵢ] = σ²(1 - hᵢᵢ)` | Residuals |
| `Cov_resid_ne` | `Cov[eᵢ, eⱼ] = -σ²hᵢⱼ`（`i ≠ j`） | Residuals |
| `not_indepFun_resid` | 残差之间不独立 | Residuals |
| `SSE_eq_sum_sq` | `SS_Res = ∑eᵢ²` | Residuals |
| `integral_sq_residMatRV` | `E[eᵢ²] = σ²(1 - hᵢᵢ)` | Residuals |
| `E_SSE` | `E[SS_Res] = (n - p)σ²` | Residuals |
| `E_MSRes'` | `E[MS_Res] = σ²` | Residuals |
| `hatMat_diag_eq_sum_sq` | `hᵢᵢ = ∑ₖhᵢₖ²` | Press |
| `hatMat_diag_nonneg / hatMat_diag_le_one` | `0 ≤ hᵢᵢ ≤ 1` | Press |
| `pressResid` | PRESS 残差 `e₍ᵢ₎ = eᵢ/(1 - hᵢᵢ)` | Press |
| `PRESS` | `∑e₍ᵢ₎²` | Press |
| `Var_pressResid` | `Var[e₍ᵢ₎] = σ²/(1 - hᵢᵢ)` | Press |
| `pressResid_std_sq` | 标准化 PRESS 残差的平方 | Press |
| `SSRes_le_PRESS` | `SS_Res ≤ PRESS` | Press |
| `R2pred / R2fit` | `1 - PRESS/SS_T`、`1 - SS_Res/SS_T` | Press |
| `R2pred_le_R2fit` | `R²_pred ≤ R²` | Press |

## Chapter 5 · 变换与加权

| 定理 | 内容 | 文件 |
|---|---|---|
| `log_log_linear` | `log(β₀x^β₁) = log β₀ + β₁log x` | Transform |
| `log_exp_linear` | `log(β₀e^{β₁x}) = log β₀ + β₁x` | Transform |
| `reciprocal_linear` | `1/(x/(β₀x - β₁)) = β₀ - β₁/x` | Transform |
| `boxCox` | Box–Cox 变换 `(y^λ - 1)/(λẏ^{λ-1})` | Transform |
| `boxCox_affine` | 它只是 `y^λ` 的仿射变换（尺度 + 平移） | Transform |
| `boxCox_tendsto` | `λ → 0` 时 `(y^λ - 1)/λ → ln y` | Transform |
| `boxCoxLogLik / boxCoxLogLik_le_iff` | `L(λ) = -(n/2)ln SS_Res`，`max L ⟺ min SS_Res` | Transform |
| `wlsBeta` | `β̂ = (X′WX)⁻¹X′Wy` | Weighted |
| `gram_mul / gram_vec` | `(DX)′(DX) = X′(D′D)X` | Weighted |
| `wlsBeta_eq_betaHat` | `D′D = W` 时，WLS = 缩放后的 OLS | Weighted |
| `wlsBeta_one` | `W = I` 时退化为 OLS | Weighted |
| `wls_normal_equation` | `(X′WX)β̂ = X′Wy` | Weighted |
| `wSSE` | `∑ᵢwᵢ(yᵢ - (Xβ)ᵢ)²` | Weighted |
| `wSSE_eq_sse` | `wᵢ = dᵢ²` 时等于按行缩放后的 `SS_Res` | Weighted |
| `wSSE_min` | `wlsBeta` 最小化加权残差平方和 | Weighted |
| `diagonal_mulVec_apply` | 对角矩阵乘向量：逐元素相乘 | Weighted |

## Chapter 8 · 指示变量

| 定理 | 内容 | 文件 |
|---|---|---|
| `addModel2_table` | 两水平加法模型：两条平行线 | Indicator |
| `addModel2_parallel` | 每个水平的斜率都是 `β₁` | Indicator |
| `addModel2_diff` | `β₂` 是控制 `x₁` 后两水平的均值差 | Indicator |
| `addModel3_table` | 三水平加法模型，`A` 为参照水平 | Indicator |
| `addModel3_diff_free` | 指示变量不施加度量：任意水平差都可由参数实现 | Indicator |
| `interModel2_table` | 交互模型：截距与斜率都随水平变 | Indicator |
| `interModel2_identical_iff` | 两条线重合 ⟺ `β₂ = β₃ = 0` | Indicator |
| `interModel2_parallel_iff` | 两条线平行 ⟺ `β₃ = 0` | Indicator |
| `addModel2f_table` | 两个定性因子：四种组合，四条平行线 | Indicator |
| `interModel2fs_table` | 两个因子各自与 `x₁` 交互 | Indicator |
| `interModel2fi_table` | 加 `β₆x₂x₃`：`β₆` 落在截距上 | Indicator |
| `allocModel_table` | 分配编码：截距随编码线性增长 | Indicator |
| `allocModel_equal_spacing` | 相邻水平差恒为 `β₂`（等距约束） | Indicator |
| `anova_means_eq_iff` | `μ₁ = μ₂ = μ₃ ⟺ β₁ = β₂ = 0` | Anova |
| `anova_reparam` | 三个均值唯一确定三个回归参数 | Anova |
| `anovaX_gram` | `X′X = [[9,3,3],[3,3,0],[3,0,3]]` | Anova |
| `anovaX_fullRank` | 设计矩阵满秩，`β̂` 有定义 | Anova |

161 条定理与引理，`lake build` 通过，无 `sorry`。
