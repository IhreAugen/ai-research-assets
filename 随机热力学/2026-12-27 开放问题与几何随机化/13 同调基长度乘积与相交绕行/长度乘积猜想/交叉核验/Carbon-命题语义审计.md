# 交稿前主命题语义与反例审计报告

本报告以“假设 Lean 形式化虽通过公理核查，但顶层定义可能因隐含退化、测度归一错位或弱化条件而证明了错题”为出发点，在严格限定的只读范围内（[bkp-expanded.tex](../bkp-expanded.tex) 第 1、7 节，[Verify.lean](../Lean/Verify.lean)，以及 `Lean/BKP/` 下的 [Target.lean](../Lean/BKP/Target.lean)、[FullTarget.lean](../Lean/BKP/FullTarget.lean)、[SurfacePair.lean](../Lean/BKP/SurfacePair.lean)、[SurfaceBounds.lean](../Lean/BKP/SurfaceBounds.lean)、[CanonicalSurface.lean](../Lean/BKP/CanonicalSurface.lean)、[Density.lean](../Lean/BKP/Density.lean)、[DensityUnity.lean](../Lean/BKP/DensityUnity.lean)、[DensitySurface.lean](../Lean/BKP/DensitySurface.lean)、[Pair.lean](../Lean/BKP/Pair.lean)、[PairMetric.lean](../Lean/BKP/PairMetric.lean)、[IntersectionOrient.lean](../Lean/BKP/IntersectionOrient.lean) 及其直接关联定义文件 [IntersectionVolume.lean](../Lean/BKP/IntersectionVolume.lean)、[SurfaceProduct.lean](../Lean/BKP/SurfaceProduct.lean)、[SurfaceBasis.lean](../Lean/BKP/SurfaceBasis.lean)、[Constants.lean](../Lean/BKP/Constants.lean)、[Singular.lean](../Lean/BKP/Singular.lean)、[Coarea.lean](../Lean/BKP/Coarea.lean)、[CoareaIso.lean](../Lean/BKP/CoareaIso.lean)、[CoareaFrame.lean](../Lean/BKP/CoareaFrame.lean)、[CoareaDensity.lean](../Lean/BKP/CoareaDensity.lean)、[CoareaNormalization.lean](../Lean/BKP/CoareaNormalization.lean)、[CoareaCoordinates.lean](../Lean/BKP/CoareaCoordinates.lean)、[CoareaSurface.lean](../Lean/BKP/CoareaSurface.lean)、[CoareaPolarBody.lean](../Lean/BKP/CoareaPolarBody.lean)、[CoareaPolarAreaBase.lean](../Lean/BKP/CoareaPolarAreaBase.lean)、[CoareaMotionSmooth.lean](../Lean/BKP/CoareaMotionSmooth.lean)、[IntersectionForm.lean](../Lean/BKP/IntersectionForm.lean)、[SignedEdge.lean](../Lean/BKP/SignedEdge.lean)、[SignedEdgeJump.lean](../Lean/BKP/SignedEdgeJump.lean)、[SignedRead.lean](../Lean/BKP/SignedRead.lean)、[SignedForm.lean](../Lean/BKP/SignedForm.lean)、[SignedExchange.lean](../Lean/BKP/SignedExchange.lean)、[SignedJacobian.lean](../Lean/BKP/SignedJacobian.lean)、[SignedCap.lean](../Lean/BKP/SignedCap.lean)——注：代码库中 `SignedVolume` 定义于 `SignedJacobian.lean` 第 28–33 行与 `SignedForm.lean` 第 63–144 行，无单独的 `SignedVolume.lean` 文件），对 Balacheff–Karam–Parlier（BKP）猜想 1.6、3.2 与 3.9 的形式化语义作逐项反例排查。

---

## 一、七项核心语义的反例攻击与代码证据核查

### 1. 黎曼张量到距离、流形无边紧连通假设与空真风险
- **反例企图 1（类型类空真或拓扑脱节）**：[Verify.lean](../Lean/Verify.lean)（L13–17）与 [Target.lean](../Lean/BKP/Target.lean)（L66–71）同时要求 `[MetricSpace M]` 与 `[IsRiemannianManifold 𝓘(ℝ, Plane) M]`。若两者隐含矛盾，或 `MetricSpace M` 的拓扑可以异于流形原拓扑，或允许空空间/带边流形，则全称命题空真或偏离原题。
- **反驳证据（无漏洞）**：
  1. **从纯光滑张量无条件构造距离**：[CanonicalSurface.lean](../Lean/BKP/CanonicalSurface.lean)（L82–86, L108–163）的输入**完全不含 `MetricSpace` 与 `IsRiemannianManifold`**，仅输入紧致、连通、Hausdorff（`[T2Space M] [CompactSpace M] [ConnectedSpace M]`）的无边光滑二维流形（模型空间 `Plane = EuclideanSpace ℝ (Fin 2)` 与无角模型 `𝓘(ℝ, Plane)` 严格排除了半平面边界）及光滑黎曼切丛度量 `[IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane ...]`。
  2. **拓扑与路径积分严格一致**：`CanonicalSurface.metric`（L47–50）先以 Mathlib 的 `EMetricSpace.ofRiemannianMetric`（分段 $C^1$ 曲线积分 $\int \|\dot\gamma\|_g\,\mathrm{d}t$ 的下确界 `riemannianEDist`）构造扩展度量，由紧 Hausdorff 流形的 $T_3$ 性使诱导拓扑**按定义等于**原拓扑（`topology_eq : ... = t := rfl`，L52–54），再由连通性排除无穷距离（`finite_distance`，L41–44）转成实距离 `dist x y = (riemannianEDist J x y).toReal`（L60–62）并满足 `IsRiemannianManifold`（`metric_is`，L65–69）。
  3. **非空性双保险**：Mathlib 的 `ConnectedSpace` 自带 `toNonempty : Nonempty M`，且前提 `0 < modTwoRank M` / `2 ≤ b` / `0 < g` 亦独立排除空流形。

### 2. 闭测地线的正有限长、接缝处光滑性与端点闭合
- **反例企图 2A（扩展实数 `⊤.toReal = 0` 作弊）**：若允许不可求长闭路 `path.length = ⊤`，则 `.toReal` 输出 `0`，使长度乘积恒为 $0$。
  - **阻断**：`ClosedGeodesic`（[Target.lean](../Lean/BKP/Target.lean) L32–39）及无包装版 `Verify.lean`（L24）、`CanonicalSurface.path_product`（L195–196）均同时要求 `0 < path.length` 与 `path.length ≠ ⊤`（`< ⊤`），导出严格正实长 `0 < γ.len`（`Target.lean` L43–44）。
- **反例企图 2B（基点 $t=0\equiv 1$ 处带折角的测地套索）**：`Path base base` 在区间 $(0,1)$ 内为测地线，但在端点 `base` 处首尾切向成角（仅是 geodesic loop 而非 closed geodesic）。
  - **阻断**：`localMin`（`Target.lean` L27–28, L37–38）使用圆周短弧参数差 `circleGap s t = min |s - t| (1 - |s - t|)`。取 $s=\varepsilon$、$t=1-\varepsilon$（$2\varepsilon<\delta$），有 `circleGap s t = 2ε`，强制 $\operatorname{dist}(\gamma(\varepsilon),\gamma(1-\varepsilon)) = 2\varepsilon L = \operatorname{dist}(\gamma(\varepsilon),\mathrm{base})+\operatorname{dist}(\mathrm{base},\gamma(1-\varepsilon))$，折角在黎曼流形上由严格缩角直接排除。更进一步，[IntersectionOrient.lean](../Lean/BKP/IntersectionOrient.lean) 的 `geodesic_periodic`（L156–174）利用对角线距离平方光滑性严格证出：**任意 `ClosedGeodesic M` 的周期 $1$ 延拓在一切 $u\in\mathbb{R}$（含整数接缝点 $u=0,1$）处均为速度非零的 $C^\infty$ 光滑浸入**；同时 `CanonicalSurface.length_check`（L168–185）证出 `p.length` 等于 `riemannianEDist` 有限顺序分割和的上确界，且 `PairMetric.unit_of_run`（L170–205）证出弧长参数在中心切空间等距坐标下速度范数恒为 $1$（即原参数速度恒为 `c.len`）。

### 3. 面积的 Gram 积分：$\pi/4$ 归一化、$\ell^\infty/\ell^2$ 测度陷阱与可积性
- **反例企图 3A（归一化系数或 `ℝ × ℝ` 的 $\ell^\infty$ 度量污染）**：Mathlib 的 `μH[2]` 以 $(\operatorname{diam} U_i)^2$ 定义，不含单位圆面积因子；同时参数平面 `Point = ℝ × ℝ` 在 Mathlib 中默认携带 $\ell^\infty$ 范数而非欧氏 $\ell^2$ 范数。若将 $\ell^\infty$ 下的 Hausdorff 测度混作面积，会出现常数倍率偏差。
  - **阻断**：
    1. 在曲面上：`surfaceArea X := (π / 4) * (μH[2] univ).toReal`（[Target.lean](../Lean/BKP/Target.lean) L48–51）纯由曲面黎曼路径距离 `dist` 的二维 Hausdorff 测度定义。[CoareaNormalization.lean](../Lean/BKP/CoareaNormalization.lean)（L30–137）结合平面等直径不等式（[CoareaIso.lean](../Lean/BKP/CoareaIso.lean)）与 Besicovitch 闭圆盘覆盖定理，严格算出欧氏 $\ell^2$ 平面 `Flat = EuclideanSpace ℝ (Fin 2)` 上的 Haar 标定因子 `planeScale = π / 4`（`planeScale_eq`，L114），从而 `(μHE[2] univ).toReal = surfaceArea X`（[CoareaSurface.lean](../Lean/BKP/CoareaSurface.lean) L25–30）。
    2. 在参数域上：[Density.lean](../Lean/BKP/Density.lean)（L41–57, L128–132）完全不用 `Point` 的 $\ell^\infty$ Hausdorff 测度，而是对**二维 Lebesgue 乘积测度** `plane = (volume : Measure ℝ).prod volume` 积分坐标切向量 $\partial_u\psi, \partial_v\psi \in T_{\psi(p)}M$ 在真实黎曼内积下的 Gram 行列式平方根 $\sqrt{\det\langle\partial_a\psi,\partial_b\psi\rangle_g} = \sqrt{g_{11}g_{22}-g_{12}^2}$；底层 [CoareaFrame.lean](../Lean/BKP/CoareaFrame.lean)（L49–50, L100–126 `frame_area`）先通过 `G.frame : Point → Flat` 映入真正的 $\ell^2$ 欧氏平面应用 `euclideanHausdorffMeasure_eq_volume`，再由保体积等价 `PiLp.volume_preserving_ofLp` 回到 `plane`，彻底避开了 $\ell^\infty$ 距离陷阱。
- **反例企图 3B（Bochner 积分不可积默认返回 $0$ 或无穷测度 `.toReal = 0`）**：
  - **阻断**：`CanonicalSurface.area_check`（L93–104）显式证明 `0 < μH[2] univ ∧ μH[2] univ < ⊤`；[Density.lean](../Lean/BKP/Density.lean) `chart_integrable`（L101–113）对任意（乃至无界）参数域上的可测块 $s\subseteq C.e.\mathrm{source}$ 证明了 `IntegrableOn (jacobian C) s plane`，并用非负函数 `integral_eq_lintegral_of_nonneg_ae` 与 `lintegral` 对齐（L91–98）；[DensityUnity.lean](../Lean/BKP/DensityUnity.lean)（L40–67, L97–115）同样证明了带权可积性及紧曲面上有限光滑图册分块和从属光滑单位分解的存在性，[DensitySurface.lean](../Lean/BKP/DensitySurface.lean)（L32–73）直接将主定理右侧的 `surfaceArea X` 等号替换为经典黎曼面积积分 `chartArea` 与 `weightedArea`。

### 4. 奇异同调模型、亏格秩 $b=2g$ 与整数交形式 `V.form`
- **奇异同调核查**（[Singular.lean](../Lean/BKP/Singular.lean) L27–90）：`Triangle = {p : I × I // p.1 ≤ p.2}` 通过仿射同胚 $(t_0,t_1,t_2)\mapsto(t_2,t_1+t_2)$ 与标准二维单形 $\Delta^2$ 逐面精确对应（$\delta_0\leftrightarrow\mathrm{back},\,\delta_1\leftrightarrow\mathrm{diag},\,\delta_2\leftrightarrow\mathrm{front}$），`face` 恰为 $\delta_0-\delta_1+\delta_2$；`cyclesMod` 为 $\ker\partial_1$ 在 $C_1/\operatorname{im}\partial_2$ 中的像，因 $\operatorname{im}\partial_2\le\ker\partial_1$（L69），由第一同构定理与标准奇异同调群 $\ker\partial_1/\operatorname{im}\partial_2$ 典范线性同构，`loopClass R p` 恰为闭路基本类推前。
- **亏格与偶秩核查**（[SurfaceBounds.lean](../Lean/BKP/SurfaceBounds.lean) L29–46, L65–70）：`oriented_rank_even` 在整基上对 `V.form` 取矩阵 $K$，由反对称性 $K^{\mathsf T}=-K$ 与非退化性 $\det K\neq 0$ 证出 $(-1)^b=1$，即 $b=\mathrm{modTwoRank}\,X$ 必为偶数，从而 `surfaceGenus X := modTwoRank X / 2` 严格满足 $b = 2g$（且 $\operatorname{rank}_{\mathbb{Z}} H_1(X;\mathbb{Z}) = 2g$）。
- **整数代数交数核查**（[SignedJacobian.lean](../Lean/BKP/SignedJacobian.lean) L28–33, L144–182；[SignedForm.lean](../Lean/BKP/SignedForm.lean) L110–139；[SignedRead.lean](../Lean/BKP/SignedRead.lean) L76–121）：`V : SignedVolume M` 选定处处非零连续体积二形式 `vol`。对任意光滑嵌入单圈 $c$ 的双侧管带 $B$，局部跃变值由 `B.face V = sgn(vol(c', ∂_r))` 校准（`at_tangent`：`vol(c', w) = B.jac * dr(w)`），经 `SignedForm.left/right` 延拓得到的双线性形式 `V.form : H1 ℤ M →ₗ[ℤ] H1 ℤ M →ₗ[ℤ] ℤ` 满足反对称、交替、非退化、模二约化恰等于无定向交形式 `surfaceForm M`（`form_reduce`），且在横截闭路上逐点计入 $\operatorname{sgn}(\mathrm{vol}_x(\dot\gamma_1,\dot\gamma_2))\in\{\pm 1\}$，正是标准的一维整同调代数交数。

### 5. 两条简单闭测地线恰交一次与切空间横截性
- **反例企图 5A（多次绕行或非嵌入单射）**：`Pair.Simple c` 定义为 `Set.InjOn c.path (Set.Ico 0 1)`（[Pair.lean](../Lean/BKP/Pair.lean) L1031）。因 `c.path 0 = c.path 1`，通过商圆同胚 `AddCircle.equivIco 1 0`（[PairMetric.lean](../Lean/BKP/PairMetric.lean) L48–103），它在紧群 $\mathbb{R}/\mathbb{Z}$ 上连续单射到 Hausdorff 空间 $X$，配合 `geodesic_periodic` 的处处光滑浸入性，其像严格是光滑嵌入圆（排除重数 $\ge 2$ 的覆盖闭测地线）。
- **反例企图 5B（三次拐点相切 $y=0$ 与 $y=x^3$：几何只交一点且模二交数为 $1$，但切向共线不横截）**：
  - **阻断**：在 [PairMetric.lean](../Lean/BKP/PairMetric.lean) 的 `independent_at_crossing`（L1137–1161）中，若两条闭测地线在唯一公共点 $x$ 处的单位切导数 $v,w\in T_x X$ 线性相关，则因 $\|v\|=\|w\|=1$ 必有 $v=\pm w$；测地正规形初值唯一性（`SmoothSquare.initial_data`，L1013–1044）立即迫使两曲线在 $x$ 附近共享一整段正长度弧（`run c s 1 r ∈ Trace c ∩ Trace d`，且距离 $x$ 为 $r>0$），与 `Trace c ∩ Trace d = {x}` 直接矛盾！因此 [SurfacePair.lean](../Lean/BKP/SurfacePair.lean) 的 `bkp_pair`（输出 `HasOrientedPair`，`PairMetric.lean` L1200–1212）不仅给出几何交集为单点 `{x}`，而且**显式证出了交点切空间中两个单位切向量的实线性无关性 `LinearIndependent ℝ ![v, w]`** 以及适当定向下切标架行列式严格为正 `0 < b.det ![v, e • w]`。

### 6. 对数常数、$b=1$ 端点病态与 BKP 1.6 / 3.2 / 3.9 公式逐项核算
- **$b=1$ 字面障碍**：在实射影平面 $\mathbb{RP}^2$（$b=1$）上，$\ln 1 = 0$ 使字面公式 $(c\ln b)^b(A/b)^{b/2}=0$ 不可能成立（[SurfaceBounds.lean](../Lean/BKP/SurfaceBounds.lean) L16–21 `rank_one_obstruction` 已形式化证伪该端点）。定理 1 使用 $L_b = \log_2(2b) = \ln(2b)/\ln 2$ 同时覆盖 $b=1$ 与 $b\ge 2$。
- **猜想 1.6 / 3.2（$b\ge 2$）常数与指数**：[Constants.lean](../Lean/BKP/Constants.lean) L59–67 `log_conversion` 证明对 $b\ge 2$ 有 $64 L_b \le \frac{128}{\ln 2}\ln b < 185\ln b$（实际 $128/\ln 2 \approx 184.665$）。[SurfaceProduct.lean](../Lean/BKP/SurfaceProduct.lean) L44–55 `bkp_product` 与 [Verify.lean](../Lean/Verify.lean) L19–35 给出 $\prod_{i=1}^b \ell(\gamma_i) \le (185\ln b)^b (A/b)^{b/2}$，与原文猜想 1.6、3.2 的 $(c\log b)^b(A/b)^{b/2}$ 逐字符一致。
- **猜想 3.9（$g\ge 1$）常数与分母 $g$**：论文推论 2（[bkp-expanded.tex](../bkp-expanded.tex) L71）写为 $64^2 L_{2g}^2 \frac{A}{2g}$；[SurfacePair.lean](../Lean/BKP/SurfacePair.lean) L36–52 `bkp_pair` 与 [SurfaceBounds.lean](../Lean/BKP/SurfaceBounds.lean) L73–90 `bkp_signed_pair` 将分母中的因子 $2$ 收入常数平方内：由 $(185)^2/2 = 17112.5 < 17161 = 131^2$，严格证出
  $$
  c.\mathrm{len}\cdot d.\mathrm{len} \le \bigl(131\ln(2g)\bigr)^2 \frac{\mathrm{surfaceArea}(X)}{g},
  $$
  与 BKP 猜想 3.9 的 $(c\log(2g))^2 A/g$（取统一常数 $c=131$，或与 1.6/3.2 共用单一常数 $c=185$）完全吻合。

---

## 二、四类审计归类（真实证明 / 外部标准识别 / 建议补强 / 未读边界）

### （一）代码已真实端到端证明的核心结论
1. **猜想 1.6 / 3.2 及可定向整系数共同基定理**：`SurfaceFull.surface_full`、`SurfaceBounds.product_integral`、`SurfaceProduct.bkp_product`、`CanonicalSurface.log_product`、`CanonicalSurface.path_product`（含从纯光滑黎曼张量生出距离、同一批闭测地线兼为 $\mathbb{Z}$ 基与 $\mathbb{F}_2$ 基、面积等于有限分块或光滑单位分解下的经典 Gram 行列式平方根 Lebesgue 积分 `DensitySurface.bkp_product_gram` / `product_integral_weighted`）。
2. **猜想 3.9 的两种精确形态**：`SurfacePair.bkp_pair`（两条简单闭测地线在唯一点 `{x}` 处切向量线性无关横截相交、模二交数为 $1$、长度积 $\le (131\ln(2g))^2 A/g$）与 `SurfaceBounds.bkp_signed_pair` / `CanonicalSurface.signed_pair`（同一对简单闭测地线单点相交且有向整系数代数交数 `V.form [c] [d] ≠ 0`）。

### （二）依赖外部标准教科书定义的等价识别（非漏洞，属数学语义接口）
1. **闭测地线的微分方程识别**：代码以“周期延拓处处 $C^\infty$ 浸入、常速正有限长且在圆周 `< δ` 短弧上精确实现黎曼路径下确界距离”定义 `ClosedGeodesic`；将其识别为 Levi-Civita 联络下 $\nabla_{\dot\gamma}\dot\gamma = 0$ 的常速解属标准黎曼几何第一变分等价定理（`PairMetric.lean` 走对角线距离平方 $C^2$ 正规形路线，未形式化 Christoffel 符号）。
2. **可定向闭曲面亏格识别**：代码以 `surfaceGenus X := modTwoRank X / 2`（已证 $b=\mathrm{modTwoRank}\,X=\operatorname{rank}_{\mathbb{Z}} H_1(X;\mathbb{Z})$ 为偶数）刻画亏格 $g$；将其识别为环柄连通和个数 $\#_{i=1}^g \mathbb{T}^2$ 或 $(2-\chi(X))/2$ 属闭曲面分类标准定理。
3. **宇宙层级 `M : Type`（`Type 0`）**：顶层定理量化于 `Type 0` 上的流形；因一切具体光滑二维流形均可嵌入 $\mathbb{R}^4 : \mathrm{Type}\,0$，不损失任何几何对象。

### （三）交稿前建议补强的 3 处细微接口与文本错配（均非数学错误，极易修补）
1. **`bkp_signed_pair` 与 [Verify.lean](../Lean/Verify.lean) 丢弃了 `bkp_pair` 已证的切向量线性无关字段，且只写 `≠ 0` 未写 `= 1`**：
   - 位置：[SurfaceBounds.lean](../Lean/BKP/SurfaceBounds.lean) L73–90，[Verify.lean](../Lean/Verify.lean) L36–43 与 L60–66，对照论文推论 2（[bkp-expanded.tex](../bkp-expanded.tex) L69 *"meeting transversely at exactly one point"* 与 L1004 *"oriented so that their integral intersection number is $+1$"*）。
   - 实况：`SurfacePair.bkp_pair` 返回的 `HasOrientedPair` **已经证出了**交点处单位切向量 `LinearIndependent ℝ ![v, w]`，但在 `Verify.lean` L42 与 `SurfaceBounds.bkp_signed_pair` L81 的模式匹配中用 `_` 丢弃了该横截性见证；同时 `bkp_signed_pair` 由模二交数等于 $1$ 推出整交数为奇数故 `≠ 0`（这**已完全满足** BKP 猜想 3.9 原文的“非零代数交数”），但若想同时对齐论文第 1004 行的 `$+1$`，只需对 `geodesicLoop d hd` 调用 `SignedEdge.crosses_path`（必要时将 `d.path` 反向为 `d.path.symm`，保持 `Simple`、`Trace` 与长度不变）即可在 `bkp_signed_pair` 中同时保留 `LinearIndependent ℝ ![v, w]` 与 `V.form [c] [d] = 1`。
2. **[Verify.lean](../Lean/Verify.lean) 未展示已有的“无预设 `MetricSpace`”与“经典 Gram 面积积分”桥接定理**：
   - 位置：[Verify.lean](../Lean/Verify.lean) L1–71。
   - 建议：挑剔的外部审稿人若只打开 `Verify.lean`，可能质疑 `[MetricSpace X] [IsRiemannianManifold ...]` 是否循环预设了距离、以及 `(π/4) * μH[2]` 是否真等于经典面积积分 $\int\sqrt{\det g}\,\mathrm{d}x\,\mathrm{d}y$。既然 [CanonicalSurface.lean](../Lean/BKP/CanonicalSurface.lean)（`log_product` / `path_product`）与 [DensitySurface.lean](../Lean/BKP/DensitySurface.lean)（`bkp_product_gram` / `product_integral_weighted`）已经完整证明了这两座桥梁，建议在 `Verify.lean` 末尾补入对这两个定理的 `example` 或 `#print axioms`，一劳永逸消除外部读者的语义疑虑。
3. **英文稿两处遗留文本错配**（[bkp-expanded.tex](../bkp-expanded.tex) L101, L1010）：
   - L1010 仍写 *"They do not yet give an end-to-end formal proof of Theorem~\ref{thm:main}"*，与 `Verify.lean` 中已闭合的 `surface_full`、`bkp_product`、`bkp_signed_pair` 不符；L101 在定义亏格 $g$ 之前写 *"free of rank $2g$"*，宜并列注明 $b=\dim_{\mathbb{F}_2}H_1(S;\mathbb{F}_2)=2g$。

### （四）本轮未读底层文件声明
本轮严格按授权列表及直接定义链审阅，未展开读取以下中层证明实现文件：`AreaPositive.lean`、`Area.lean`、`Diagonal` 系列（提供 `diagonal_C2` / `diagonal_smooth`）、`Represent.lean` / `Local.lean` / `Net.lean`、`TubeBase.lean` / `TubeOrientation.lean` / `TubeCaps.lean`、`SignedPotential.lean` / `SignedNatural.lean`、`IntersectionExchange.lean` / `IntersectionVolume` 上游多边形交换文件及 `CapCrossings.lean`。
