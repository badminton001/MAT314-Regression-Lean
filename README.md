# MAT314-Regression-Lean

MAT314 回归分析的 Lean 4 形式化。

## 构建

```bash
lake build                           # 全量构建
./check.sh Mat314/Ch02/Anova.lean    # 单文件检查
```

## 结构

```text
Mat314.lean                 汇总导入
Mat314/
├── Basic.lean              样本均值、校正平方和、最小二乘估计量、拟合值、残差与求和恒等式
├── Ch02/
│   ├── LeastSquares.lean   准则函数、偏导数、正规方程、配方与最小点唯一性
│   ├── Residuals.lean      残差与拟合值的正交性质
│   ├── Anova.lean          平方和分解、SS_R = β̂₁Sₓᵧ 与 R²
│   ├── FTest.lean          t₀² = F₀
│   ├── NoIntercept.lean    过原点回归与反例
│   ├── Correlation.lean    样本相关系数与 R²、β̂₁ 的关系
│   ├── Moments.lean        线性组合矩、估计量无偏性、方差、协方差与 Gauss–Markov 定理
│   ├── MaxLikelihood.lean  正态对数似然的一阶偏导与驻点条件
│   └── SigmaSq.lean        残差均方的无偏性与极大似然方差估计的有偏性
├── Ch03/
│   ├── Matrix.lean         矩阵形式的估计量、帽子矩阵、残差生成矩阵与最小性
│   └── Moments.lean        多元回归系数的无偏性与协方差矩阵
├── Ch04/
│   ├── Residuals.lean      残差的均值、方差、协方差、非独立性与 E[SS_Res]
│   └── Press.lean          杠杆值范围、PRESS 残差、PRESS 统计量与预测 R²
├── Ch05/
│   ├── Transform.lean      可线性化函数、Box–Cox 变换与剖面对数似然
│   └── Weighted.lean       广义/加权最小二乘与加权残差平方和
├── Ch08/
│   ├── Indicator.lean      指示变量编码、交互模型与分配编码
│   └── Anova.lean          方差分析的回归提法与设计矩阵满列秩性
├── Ch09/
│   └── Collinearity.lean   单位长度标准化、相关矩阵的逆与方差膨胀因子
├── Ch10/
│   ├── Subset.lean         子模型、偏差与均方误差、残差平方和的期望与预测
│   └── Criteria.lean       判定系数、调整 R²、MS_Res、Mallows C_p、AIC 与 BIC
└── Ch11/
    ├── Validation.lean     新数据上的预测误差统计量、期望与方差
    └── Duplex.lean         标准化与 Cholesky 正交化、数据拆分的 Sₓₓ 界与样本量规则
```

## Chapter 2 · 简单线性回归

| 名称 | 内容 | 文件 |
|---|---|---|
| `Sxx_eq'` | `Sₓₓ = ∑ᵢ xᵢ² - (∑ᵢ xᵢ)² / n` | Basic |
| `Sxy_eq'` | `Sₓᵧ = ∑ᵢ xᵢyᵢ - (∑ᵢ xᵢ)(∑ᵢ yᵢ) / n` | Basic |
| `beta1Hat_eq_sum` | `β̂₁ = ∑ᵢ cᵢyᵢ` | Basic |
| `S` | 准则函数 `∑ᵢ (yᵢ - β₀ - β₁xᵢ)²` | LeastSquares |
| `hasDerivAt_S_beta0` | `∂S/∂β₀ = -2∑ᵢ (yᵢ - β₀ - β₁xᵢ)` | LeastSquares |
| `hasDerivAt_S_beta1` | `∂S/∂β₁ = -2∑ᵢ xᵢ(yᵢ - β₀ - β₁xᵢ)` | LeastSquares |
| `sum_resid_eq_zero` | `∑ᵢ eᵢ = 0` | LeastSquares |
| `sum_x_resid_eq_zero` | `∑ᵢ xᵢeᵢ = 0` | LeastSquares |
| `sum_sq_centered` | `∑ᵢ (u + vxᵢ)² = n(u + vx̄)² + Sₓₓv²` | LeastSquares |
| `S_delta` | `S(b) - S(β̂) = ∑ᵢ (u + vxᵢ)²` | LeastSquares |
| `S_min` | `β̂` 使准则函数达到最小 | LeastSquares |
| `S_eq_iff` | 最小点唯一：`S(b) = S(β̂) ↔ b = β̂` | LeastSquares |
| `sum_y_eq_sum_fitted` | `∑ᵢ yᵢ = ∑ᵢ ŷᵢ` | Residuals |
| `beta0Hat_add_beta1Hat_mul_xbar` | `β̂₀ + β̂₁x̄ = ȳ` | Residuals |
| `sum_fitted_mul_resid` | `∑ᵢ ŷᵢeᵢ = 0` | Residuals |
| `anova_decomp` | `SS_T = SS_Res + SS_R` | Anova |
| `SSR_eq` | `SS_R = β̂₁Sₓᵧ` | Anova |
| `R2_eq` | `R² = 1 - SS_Res / SS_T` | Anova |
| `R2_bounds` | `0 ≤ R² ≤ 1` | Anova |
| `t0_sq_eq_F0` | `t₀² = F₀` | FTest |
| `beta1Hat0` | 无截距斜率 `∑ᵢ xᵢyᵢ / ∑ᵢ xᵢ²` | NoIntercept |
| `anova_no_intercept` | `∑ᵢ yᵢ² = ∑ᵢ ŷᵢ² + SS_Res` | NoIntercept |
| `exists_sum_resid0_pos` | 无截距模型下存在 `∑ᵢ eᵢ > 0` | NoIntercept |
| `exists_R0sq_neg` | 无截距模型下存在 `R₀² < 0` | NoIntercept |
| `r_sq_eq_R2` | `r² = R²` | Correlation |
| `beta1Hat_eq_r_mul_sqrt` | `β̂₁ = r√(Sᵧᵧ / Sₓₓ)` | Correlation |
| `covariance_linComb` | 独立观测下两个线性组合的协方差 | Moments |
| `E_beta1Hat` | `E[β̂₁] = β₁` | Moments |
| `Var_beta1Hat` | `Var[β̂₁] = σ² / Sₓₓ` | Moments |
| `E_beta0Hat` | `E[β̂₀] = β₀` | Moments |
| `Var_beta0Hat` | `Var[β̂₀] = σ²(1 / n + x̄² / Sₓₓ)` | Moments |
| `cov_ybar_beta1Hat` | `Cov[ȳ, β̂₁] = 0` | Moments |
| `cov_beta0Hat_beta1Hat` | `Cov[β̂₀, β̂₁] = -σ²x̄ / Sₓₓ` | Moments |
| `gauss_markov` | `β̂₁` 在线性无偏估计量中方差最小 | Moments |
| `logLik` | 正态误差对数似然 `ℓ(β₀, β₁, σ²)` | MaxLikelihood |
| `hasDerivAt_logLik_beta0` | `∂ℓ/∂β₀ = (1 / σ²)∑ᵢ (yᵢ - β₀ - β₁xᵢ)` | MaxLikelihood |
| `hasDerivAt_logLik_beta1` | `∂ℓ/∂β₁ = (1 / σ²)∑ᵢ xᵢ(yᵢ - β₀ - β₁xᵢ)` | MaxLikelihood |
| `hasDerivAt_logLik_sigma2` | `∂ℓ/∂σ² = (S - nσ²) / (2σ⁴)` | MaxLikelihood |
| `logLik_crit_at_ls` | 最小二乘估计满足 `∂ℓ/∂β₀ = ∂ℓ/∂β₁ = 0` | MaxLikelihood |
| `logLik_crit_sigma2` | `∂ℓ/∂σ² = 0 ↔ σ² = S / n` | MaxLikelihood |
| `E_SSRes` | `E[SS_Res] = (n - 2)σ²` | SigmaSq |
| `E_MSRes` | `E[MS_Res] = σ²` | SigmaSq |
| `E_mle_sigma2` | `E[σ̂²] = ((n - 2) / n)σ²` | SigmaSq |

## Chapter 3 · 多元线性回归

| 名称 | 内容 | 文件 |
|---|---|---|
| `SSE` | 准则函数 `(y - Xβ)′(y - Xβ)` | Matrix |
| `betaHat` | `β̂ = (X′X)⁻¹X′y` | Matrix |
| `fittedVec` / `residVec` | `ŷ = Xβ̂`、`e = y - ŷ` | Matrix |
| `hatMat` / `residMat` | `H = X(X′X)⁻¹X′`、`M = I - H` | Matrix |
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
| `SSE_min` | `β̂` 使残差平方和达到最小 | Matrix |
| `SSE_eq_iff` | `S(β) = S(β̂) ↔ Xβ = Xβ̂` | Matrix |
| `sum_coef_mul_mean` | `∑ₖ cⱼₖ(Xβ)ₖ = βⱼ` | Moments |
| `sum_coef_mul` | `∑ₖ cⱼₖcₗₖ = ((X′X)⁻¹)ⱼₗ` | Moments |
| `E_betaHat` | `E[β̂ⱼ] = βⱼ` | Moments |
| `Cov_betaHat` | `Cov[β̂ⱼ, β̂ₗ] = σ²((X′X)⁻¹)ⱼₗ` | Moments |
| `Var_betaHat` | `Var[β̂ⱼ] = σ²((X′X)⁻¹)ⱼⱼ` | Moments |

## Chapter 4 · 模型适合性诊断

| 名称 | 内容 | 文件 |
|---|---|---|
| `residMat_transpose` | `M′ = M` | Residuals |
| `hatMat_mul_X` / `residMat_mul_X` | `HX = X`、`MX = 0` | Residuals |
| `resid_sum_eq_zero` | 含截距时 `∑ᵢ eᵢ = 0` | Residuals |
| `residMatRV` | 残差 `eᵢ` 的随机变量形式 | Residuals |
| `E_resid` | `E[eᵢ] = 0` | Residuals |
| `Cov_resid` | `Cov[eᵢ, eⱼ] = σ²Mᵢⱼ` | Residuals |
| `Var_resid` | `Var[eᵢ] = σ²(1 - hᵢᵢ)` | Residuals |
| `Cov_resid_ne` | `Cov[eᵢ, eⱼ] = -σ²hᵢⱼ`（`i ≠ j`） | Residuals |
| `not_indepFun_resid` | `hᵢⱼ ≠ 0` 且 `σ² ≠ 0` 时残差不独立 | Residuals |
| `SSE_eq_sum_sq` | `SS_Res = ∑ᵢ eᵢ²` | Residuals |
| `integral_sq_residMatRV` | `E[eᵢ²] = σ²(1 - hᵢᵢ)` | Residuals |
| `E_SSE` | `E[SS_Res] = (n - p)σ²` | Residuals |
| `E_MSRes'` | `E[MS_Res] = σ²` | Residuals |
| `hatMat_diag_eq_sum_sq` | `hᵢᵢ = ∑ₖ hᵢₖ²` | Press |
| `hatMat_diag_nonneg` / `hatMat_diag_le_one` | `0 ≤ hᵢᵢ ≤ 1` | Press |
| `pressResid` | PRESS 残差 `e₍ᵢ₎ = eᵢ / (1 - hᵢᵢ)` | Press |
| `PRESS` | `PRESS = ∑ᵢ e₍ᵢ₎²` | Press |
| `Var_pressResid` | `Var[e₍ᵢ₎] = σ² / (1 - hᵢᵢ)` | Press |
| `pressResid_std_sq` | 标准化 PRESS 残差的平方 | Press |
| `SSRes_le_PRESS` | `SS_Res ≤ PRESS` | Press |
| `R2pred` / `R2fit` | `1 - PRESS / SS_T`、`1 - SS_Res / SS_T` | Press |
| `R2pred_le_R2fit` | `R²_pred ≤ R²` | Press |

## Chapter 5 · 变换与加权

| 名称 | 内容 | 文件 |
|---|---|---|
| `log_log_linear` | `ln(β₀x^β₁) = ln β₀ + β₁ ln x` | Transform |
| `log_exp_linear` | `ln(β₀e^{β₁x}) = ln β₀ + β₁x` | Transform |
| `reciprocal_linear` | `1 / (x / (β₀x - β₁)) = β₀ - β₁ / x` | Transform |
| `boxCox` | Box–Cox 变换 `(y^λ - 1) / (λẏ^{λ-1})` | Transform |
| `boxCox_affine` | Box–Cox 变换是 `y^λ` 的仿射变换 | Transform |
| `boxCox_tendsto` | `λ → 0` 时 `(y^λ - 1) / λ → ln y` | Transform |
| `boxCoxLogLik` / `boxCoxLogLik_le_iff` | `L(λ) = -(n / 2) ln SS_Res`，`L(s₁) ≤ L(s₂) ↔ s₂ ≤ s₁` | Transform |
| `wlsBeta` | `β̂ = (X′WX)⁻¹X′Wy` | Weighted |
| `gram_mul` / `gram_vec` | `(DX)′(DX) = X′(D′D)X`、`(DX)′(Dy) = X′(D′D)y` | Weighted |
| `wlsBeta_eq_betaHat` | `D′D = W` 时，WLS 等价于缩放后的 OLS | Weighted |
| `wlsBeta_one` | `W = I` 时退化为 OLS | Weighted |
| `wls_normal_equation` | `(X′WX)β̂ = X′Wy` | Weighted |
| `wSSE` | `∑ᵢ wᵢ(yᵢ - (Xβ)ᵢ)²` | Weighted |
| `wSSE_eq_sse` | `wᵢ = dᵢ²` 时等于按行缩放后的 `SS_Res` | Weighted |
| `wSSE_min` | `wlsBeta` 使加权残差平方和达到最小 | Weighted |

## Chapter 8 · 指示变量

| 名称 | 内容 | 文件 |
|---|---|---|
| `addModel2_table` | 两水平加法模型在两个水平上的响应函数 | Indicator |
| `addModel2_parallel` | 两水平加法模型下各水平斜率均为 `β₁` | Indicator |
| `addModel2_diff` | `β₂` 为控制 `x₁` 后两水平的均值差 | Indicator |
| `addModel3_table` | 三水平加法模型在三个水平上的响应函数 | Indicator |
| `addModel3_diff_free` | 指示变量不施加水平间度量约束 | Indicator |
| `interModel2_table` | 两水平交互模型的截距与斜率均随水平变化 | Indicator |
| `interModel2_identical_iff` | 两条回归线重合 `↔ β₂ = 0 ∧ β₃ = 0` | Indicator |
| `interModel2_parallel_iff` | 两条回归线平行 `↔ β₃ = 0` | Indicator |
| `addModel2f_table` | 双因子加法模型在四种组合上的响应函数 | Indicator |
| `interModel2fs_table` | 双因子各自与 `x₁` 交互的响应函数 | Indicator |
| `interModel2fi_table` | 含 `β₆x₂x₃` 交互项的响应函数，`β₆` 仅作用于截距 | Indicator |
| `allocModel_table` | 分配编码下截距随编码线性增长 | Indicator |
| `allocModel_equal_spacing` | 分配编码相邻水平差恒为 `β₂` | Indicator |
| `anova_means_eq_iff` | `μ₁ = μ₂ = μ₃ ↔ β₁ = 0 ∧ β₂ = 0` | Anova |
| `anova_reparam` | 三个水平均值唯一确定三个回归参数 | Anova |
| `anovaX_gram` | `X′X = [[9, 3, 3], [3, 3, 0], [3, 0, 3]]` | Anova |
| `anovaX_fullRank` | 设计矩阵满列秩，`X′X` 可逆 | Anova |

## Chapter 9 · 多重共线性

| 名称 | 内容 | 文件 |
|---|---|---|
| `wScale` | 单位长度标准化 `wᵢ = (xᵢ - x̄) / √Sₓₓ` | Collinearity |
| `sum_wScale` | 标准化回归量均值为零：`∑ᵢ wᵢ = 0` | Collinearity |
| `sum_wScale_sq` | 标准化回归量长度为 `1`：`∑ᵢ wᵢ² = 1` | Collinearity |
| `sum_wScale_mul` | 两个标准化回归量的内积等于其样本相关系数 | Collinearity |
| `r_self` | `r(x, x) = 1` | Collinearity |
| `wMat` | 逐列标准化的设计矩阵 `W` | Collinearity |
| `gram_wMat` | `(W′W)ⱼₗ` 为第 `j`、`l` 列的样本相关系数 | Collinearity |
| `gram_wMat_diag` | `W′W` 的对角元全为 `1` | Collinearity |
| `corrMat2` | 两回归量的相关矩阵 `[[1, r], [r, 1]]` | Collinearity |
| `det_corrMat2` | 相关矩阵行列式 `1 - r²` | Collinearity |
| `inv_corrMat2` | `(1 - r²)⁻¹ • [[1, -r], [-r, 1]]` | Collinearity |
| `corrMat2_inv_diag` | 逆的对角元 `1 / (1 - r²)` | Collinearity |
| `Var_betaHat_two` | 两回归量时 `Var[β̂ⱼ] = σ² / (1 - r²)` | Collinearity |
| `vif` | 方差膨胀因子 `1 / (1 - R²)` | Collinearity |
| `one_le_vif` | `0 ≤ R² < 1` 时 `VIF ≥ 1` | Collinearity |
| `vif_mono` | `VIF` 在 `R² < 1` 上单调递增 | Collinearity |
| `vif_eq_inv_diag` | `VIF` 与 `(W′W)⁻¹` 的对角元一致 | Collinearity |

## Chapter 10 · 变量选择与模型建立

| 名称 | 内容 | 文件 |
|---|---|---|
| `SubsetModel` | 子模型：均值 `X_pβ_p + X_rβ_r`、同方差 `σ²`、观测独立 | Subset |
| `biasMat` | 偏差算子 `A = (X_p′X_p)⁻¹X_p′X_r` | Subset |
| `biasSS` | 平方偏差 `β_r′X_r′M_pX_rβ_r` | Subset |
| `coef_mul_mean_sub` | `(X_p′X_p)⁻¹X_p′(X_pβ_p + X_rβ_r) = β_p + Aβ_r` | Subset |
| `biasSS_eq_norm` | 平方偏差等于残差化后的范数平方 | Subset |
| `biasSS_nonneg` | `β_r′X_r′M_pX_rβ_r ≥ 0` | Subset |
| `integral_linComb_sub` / `variance_linComb_sub` | 子模型下线性组合的期望与方差 `σ²∑ᵢ cᵢ²` | Subset |
| `E_betaHat_sub` | `E[β̂_p] = β_p + Aβ_r` | Subset |
| `E_betaHat_sub_eq` / `E_betaHat_sub_orth` | `β_r = 0` 或 `X_p′X_r = 0` 时 `β̂_p` 无偏 | Subset |
| `Cov_betaHat_sub` / `Var_betaHat_sub` | `Cov[β̂_p] = σ²(X_p′X_p)⁻¹` | Subset |
| `mse_betaHat_sub` | `E[(β̂_p - β_p)(β̂_p - β_p)′] = σ²(X_p′X_p)⁻¹ + Aβ_rβ_r′A′` | Subset |
| `E_SSE_sub` | `E[SS_Res] = β_r′X_r′M_pX_rβ_r + (n - p)σ²` | Subset |
| `E_sigmaHatSq_sub` / `le_E_sigmaHatSq_sub` | `E[σ̂²] = σ² + β_r′X_r′M_pX_rβ_r / (n - p) ≥ σ²` | Subset |
| `predRV` / `E_pred_sub` / `pred_bias_sub` | 预测值 `ŷ = x_p′β̂_p`，偏差 `x_p′Aβ_r - x_r′β_r` | Subset |
| `Var_pred_sub` | `Var[ŷ] = σ²x_p′(X_p′X_p)⁻¹x_p` | Subset |
| `predMSE_eq` | `MSE(ŷ) = Var[ŷ] + σ² + 偏差²` | Subset |
| `SSResSub` / `msResSub` / `R2sub` | 子模型残差平方和、残差均方、判定系数 `R²_p` | Criteria |
| `adjR2` / `one_sub_adjR2` | 调整判定系数，`1 - R²_Adj,p = (n - 1)MS_Res / SS_T` | Criteria |
| `adjR2_le_iff_msResSub_ge` | 调整 `R²` 与 `MS_Res` 准则等价 | Criteria |
| `adjR2_le_R2` | `R²_Adj,p ≤ R²_p` | Criteria |
| `card_submodels` | 保留 `m` 个回归量的子模型总数 `C(k, m)` | Criteria |
| `mallowsCp` / `mallowsCp_eq_of_bias_zero` | `C_p = SS_Res / MS_Res(全模型) - n + 2p`，无偏时 `C_p = p` | Criteria |
| `E_gammaP` | `E[Γ_p] = p + β_r′X_r′M_pX_rβ_r / σ²` | Criteria |
| `normalLogLik` / `neg_two_normalLogLik_mle` | `-2ℓ(σ̂²) = n ln(2π) + n ln(SS_Res / n) + n` | Criteria |
| `aic` / `aic_eq_neg_two_logLik` | `AIC = n ln(SS_Res / n) + 2p`，与 `-2ℓ(σ̂²) + 2p` 相差常数 | Criteria |
| `bic` / `bic_eq_neg_two_logLik` / `bic_eq_aic` | `BIC = n ln(SS_Res / n) + p ln n = AIC + p(ln n - 2)` | Criteria |
| `aic_lt_aic` / `bic_lt_bic` | 同一 `SS_Res` 下参数越多，AIC、BIC 越大 | Criteria |

## Chapter 11 · 回归模型的验证

| 名称 | 内容 | 文件 |
|---|---|---|
| `avgPredErr` / `avgSqPredErr` | 平均预测误差 `(1 / m)∑ᵢ (yᵢ - ŷᵢ)`、平均平方预测误差 `(1 / m)∑ᵢ (yᵢ - ŷᵢ)²` | Validation |
| `R2prediction` | 新数据判定系数 `1 - ∑ᵢ (yᵢ - ŷᵢ)² / SS_T` | Validation |
| `R2prediction_le_one` | `R²_prediction ≤ 1` | Validation |
| `R2prediction_eq_avgSqPredErr` | `R²_prediction = 1 - m·MSE_pred / SS_T` | Validation |
| `PredDataModel` | 新观测模型：均值 `μ`、同方差 `σ²`、观测两两独立 | Validation |
| `integral_sq_sub_const` | `E[(Y - c)²] = Var[Y] + (E[Y] - c)²` | Validation |
| `E_avgPredErr` | `E[(1 / m)∑ᵢ (yᵢ - ŷᵢ)] = (∑ᵢ μᵢ - ∑ᵢ ŷᵢ) / m` | Validation |
| `E_avgPredErr_eq_zero` / `E_avgPredErr_eq_zero_iff` | 预测无偏时期望为零；期望为零 `↔ ∑ᵢ μᵢ = ∑ᵢ ŷᵢ` | Validation |
| `E_avgSqPredErr` | `E[MSE_pred] = σ² + (1 / m)∑ᵢ (μᵢ - ŷᵢ)²` | Validation |
| `le_E_avgSqPredErr` | `σ² ≤ E[MSE_pred]` | Validation |
| `Var_avgPredErr` | `Var[(1 / m)∑ᵢ (yᵢ - ŷᵢ)] = σ² / m` | Validation |
| `E_MSRes_le_E_avgSqPredErr` | 估计样本的 `E[MS_Res] ≤ E[MSE_pred]` | Validation |
| `sum_wMat` / `sum_sq_wMat` | 标准化矩阵的列均值为 `0`、列长为 `1` | Duplex |
| `gram_orthonormalize` | `Z′Z = T′T` 且 `T` 可逆时 `(ZT⁻¹)′(ZT⁻¹) = I` | Duplex |
| `dot_orthonormalize` | 正交化后列内积为 `δⱼₗ` | Duplex |
| `sum_sq_orthonormalize` / `sum_mul_orthonormalize` | 正交化后每列长度为 `1`、不同列正交 | Duplex |
| `xbarOn` / `SxxOn` | 子集上的样本均值与校正平方和 | Duplex |
| `sum_sq_sub_xbarOn` | `∑_{i∈s} (xᵢ - c)² = Sₓₓ(s) + |s|(x̄_s - c)²` | Duplex |
| `SxxOn_le_Sxx` | 非空子集上的校正平方和不超过全样本 | Duplex |
| `var_split_ge` | 数据拆分使 `Var[β̂₁] = σ² / Sₓₓ` 变大 | Duplex |
| `split_half_df` | 等分样本时 `n ≥ 2p + 25` 保证 `p + 12 ≤ n / 2` | Duplex |
