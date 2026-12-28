# 对角线距离平方光滑性与 `thick_surface` 独立审查

本报告严格基于 [bkp-expanded.tex](../bkp-expanded.tex) 及 [Lean/BKP](../Lean/BKP/) 下的 [Velocity.lean](../Lean/BKP/Velocity.lean)、[Endpoint.lean](../Lean/BKP/Endpoint.lean)、[Energy.lean](../Lean/BKP/Energy.lean)、[MetricField.lean](../Lean/BKP/MetricField.lean)、[Calibration.lean](../Lean/BKP/Calibration.lean)、[SurfaceThick.lean](../Lean/BKP/SurfaceThick.lean)、[Target.lean](../Lean/BKP/Target.lean)、[Rounding.lean](../Lean/BKP/Rounding.lean)、[PairMetric.lean](../Lean/BKP/PairMetric.lean)、[Intrinsic.lean](../Lean/BKP/Intrinsic.lean) 撰写。

---

## 一、对角线距离平方 $C^\infty$ 证明的敌意检验

在本次审阅的 `Velocity → Endpoint → Energy → MetricField → Calibration` 证明链中，**未发现逻辑漏洞、循环依赖或能量/长度偷换**，`Diagonal.diagonal_smooth`（[Calibration.lean](../Lean/BKP/Calibration.lean) 273 行）与 `Diagonal.diagonal_C2`（283 行）确已从标准黎曼曲面类型类无条件消去了上一轮指出的 `DiagonalSmooth` 与 `DiagonalC2` 假设。以下记录六项关键反例与陷阱排查失败的精确原因：

1. **导入链循环嫌疑与定义偷渡排查**\
   [Velocity.lean](../Lean/BKP/Velocity.lean) 第 2 行导入了 `BKP.Rounding`，表面存在与 `Rounding.DiagonalSmooth` 循环之嫌；核查调用点可见，[Endpoint.lean](../Lean/BKP/Endpoint.lean)（217 行）与 [Energy.lean](../Lean/BKP/Energy.lean)（228 行）仅使用了 [Rounding.lean](../Lean/BKP/Rounding.lean) 第 199 行的纯 Banach 空间局部逆正则性引理 `Rounding.inverse_regular`，其上下文仅含完备赋范空间，与 `DiagonalSmooth`、`DiagonalC2` 零耦合。同时，Mathlib 的 `IsRiemannianManifold` 仅含唯一字段 `out : ∀ x y, edist x y = riemannianEDist _ x y`（即 $C^1$ 路径切范数积分的下确界），未将联络、指数映射或测地线存在性预先写入定义。

2. **反例企图一：截断度量在远处退化为零，污染边值问题或使逆矩阵奇异**\
   [MetricField.lean](../Lean/BKP/MetricField.lean) `extend_field` 用紧支撑光滑截断函数将局部平凡化度量延拓至整个 `Plane`，在半径 $r/2$ 外 `m.g` 恒为零（退化）。该退化未造成漏洞的原因在于：[Endpoint.lean](../Lean/BKP/Endpoint.lean) `equation_deriv` 仅用中心点 $a = e(x)$ 处的可逆算子 $A = m.g(a)$ 在静止路径 $(a,0) \in \mathrm{Plane} \times C(I,\mathrm{Plane})$ 处做 Banach 空间逆函数定理；随后 [Energy.lean](../Lean/BKP/Energy.lean) `local_energy`（258–270 行）利用连续性 $\mathrm{pos}(f(p)) \to \mathrm{constL}\ a$（$C(I,\mathrm{Plane})$ 一致范数），将 $p=(p_1,p_2)$ 限制在 $(a,a)$ 的充分小邻域内，迫使解曲线在**全部时刻 $t\in[0,1]$** 均留在 `Pull`、`IsInvertible`、对称性及 Cauchy–Schwarz 同时成立的中心小球内，绝不触及截断过渡区。

3. **反例企图二：丛平凡化与坐标导数错位、或第一变分漏掉速度路径对端点的隐式导数**\
   - **平凡化核对**：[MetricField.lean](../Lean/BKP/MetricField.lean) `metric_field`（139 行）在同一张量 `m.g` 下同时证出 `Push`（用 `mfderiv (extChartAt J₀ x)` 把流形切向量推入坐标）与 `Pull`（用 `mfderivWithin (extChartAt J₀ x).symm` 把坐标速度拉回流形），因无边模型 `𝓘(ℝ, Plane)` 下切丛典范平凡化的正逆线性映射恰为图册正逆导数，无标架错位。\
   - **均值修正与第一变分**：[Endpoint.lean](../Lean/BKP/Endpoint.lean) `turn_apply` 置入因子 $1/2$，`adjust A` 对速度修正项减去时间均值 `D - constL (avg D)`，使 `equation_solves` 取时间平均后精确恢复终点 `pos z 1 = p.2`，而逐点相减后常数项在 $t$ 与 $0$ 之间抵消，严格导出积分形式 Euler–Lagrange 方程 $p(t) = p(0) + \int_0^t \mathrm{force}(s)\,\mathrm ds$。[Energy.lean](../Lean/BKP/Energy.lean) `endpoint_derivative`（196 行）并未忽略端点变动引起的整条速度路径变分 `fderiv ℝ f p w`，而是借 Euler–Lagrange 方程将体内变分精确合成为全导数 $\frac{\mathrm d}{\mathrm dt}[2\,p(t)\,\delta q(t)]$（`first_variation`），积分后仅剩两端边界项；又 `solve_diagonal`（221 行）用局部左逆保证了**整条局部对角线** $(u,u)$（而非仅中心点 $(a,a)$）满足 $f(u,u)=(u,0)$，即 $W(u,u)=0$。

4. **反例企图三：全局短竞争曲线穿出坐标图绕行，逃避局部 `Calibrated` 下界**\
   若曲面在图外有拓扑捷径，仅比较留在 `chartAt Plane x` 内的曲线无法控制全局距离 `dist z w`。核查 [Calibration.lean](../Lean/BKP/Calibration.lean) `lower`（126–181 行）：证明将两端点 $z = e^{-1}(p_1), w = e^{-1}(p_2)$ 取在 $B_M(x, \rho/4)$ 内（故 $d_M(z,w) < \rho/2$），其中 $B_M(x,\rho)$ 内处处满足 `Push` 且坐标像落在双变量 `Calibrated` 乘积盒 $B(o,r)\times B(o,r)$ 的第二分量内。若全局距离 $d_M(z,w) < \sqrt{W(p_1,p_2)}$，取介于 $d_M(z,w)$ 与 $\min(\rho/2, \sqrt{W(p)})$ 之间的 $s$，由 `IsRiemannianManifold.out` 抽出**全局** $C^1$ 竞争曲线 $\gamma : \mathbb R \to M$ 满足 `pathELength J₀ γ 0 1 < s < ρ/2`。对任意 $t \in [0,1]$，由前缀弧长单调性得
   $$d_M(z, \gamma(t)) = \mathrm{riemannianEDist}(z, \gamma(t)) \le \mathrm{pathELength}(\gamma, 0, t) \le \mathrm{pathELength}(\gamma, 0, 1) < \rho/2,$$
   再由三角不等式 $d_M(\gamma(t), x) < \rho/2 + \rho/4 = \frac{3}{4}\rho < \rho$，证明**任何有资格竞争的全局短曲线必全程被困在 $B_M(x,\rho)$ 与 `Calibrated` 盒内**，无法出图逃逸。

5. **反例企图四：把积分能量当作长度平方，或在 $W=0$ 处误求平方根导数**\
   一般曲线仅有 $(\int |\dot\gamma|)^2 \le \int |\dot\gamma|^2$；但 [Energy.lean](../Lean/BKP/Energy.lean) `Solves.kinetic_time`（86 行）利用 $\mathrm{force}_t(v) = \frac{1}{2} D_v g(v,v)$ 与动量导数展开的 $-D_v g(v,v)$ 抵消，证得解曲线的瞬时动能导数恒为零，故 `energy_eq` 给出**逐时刻常速** $g_{q(t)}(v(t),v(t)) \equiv W(p)$。[Calibration.lean](../Lean/BKP/Calibration.lean) `upper`（183–233 行）将解曲线推回流形后逐点算出真实黎曼速度 $\|\dot\gamma(t)\|_g = \sqrt{W(p)}$，积分得 $d_M \le \sqrt{W(p)}$。下界侧 `competitor` 对严格正的 $\sqrt{W(p_1, e(\gamma(t))) + \varepsilon}$（$\varepsilon > 0$）求导，利用 $(\mathrm d_2 W(0,v))^2 \le 4 W\, g(v,v)$ 导出速率 $\le \|\dot\gamma(t)\|_g$，积分后再在 `competitor_limit` 中令 $\varepsilon \downarrow 0^+$，全程未在 $W=0$ 处求导。此外，[Intrinsic.lean](../Lean/BKP/Intrinsic.lean) `path_length_le_integral` 已严格桥接 $C^1$ 积分弧长 `pathELength` 与连续路径折线变差 `Path.length`。

---

## 二、`SurfaceThick.thick_surface` 与普通数学语境的吻合度及表征差异

核查 [SurfaceThick.lean](../Lean/BKP/SurfaceThick.lean) `thick_surface`（30–34 行）：
```lean
theorem thick_surface [ConnectedSpace M] (hb : 0 < modTwoRank M)
    (hs : ∀ (x : M) (p : Path x x), loopClass F₂ p ≠ 0 →
      ENNReal.ofReal (Real.sqrt (surfaceArea M / modTwoRank M)) ≤ p.length) :
    HasShortBasis F₂ M (modTwoRank M) (33 * L (modTwoRank M))
```

1. **流形假设与实例完备性**\
   `thick_surface` 的 8 个类型类参数与 [Target.lean](../Lean/BKP/Target.lean) `SurfaceClaim` **完全一致**，未夹带任何隐式附加类型类（紧度量空间在 Mathlib 中自动具有 `SecondCountableTopology`，`BorelSpace` 在内部由 `borel M` 局部构造；`RiemannianBundle` 纤维为实内积空间，严格对称正定，排除了伪黎曼退化；由紧曲面上 $H_1(M;\mathbb F_2)$ 有限生成，`0 < modTwoRank M` 精确对应“非二维球面的闭连通光滑黎曼曲面”）。

2. **两处与常规微分几何表述的细微差异（数学等价，但解读结论时须明确）**\
   - **同调收缩长 `hs` 的竞争闭路范围**：微分几何文献通常在光滑（或分段光滑）闭路上用速度积分 $\int |\dot\gamma|_g\,\mathrm dt$ 定义模二同调收缩长 $\mathrm{sys}_2(M)$，而 `hs` 对**全体连续闭路** `p : Path x x` 的变差长度 `p.length` 施加下界 $\sqrt{A/b}$（句法上前提略强）。但在紧光滑黎曼曲面上二者严格等价：一方面对 $C^1$ 闭路有 `p.length ≤ pathELength`（且局部双 Lipschitz 比较给出反向不等式）；另一方面，利用本次已无条件证出的 `Diagonal.diagonal_smooth M` 与 [Rounding.lean](../Lean/BKP/Rounding.lean) `surface_simple_loops`，任何 `p.length < \sqrt{A/b}` 的模二非零连续闭路均可分解为总长仍 $< \sqrt{A/b}$ 的有限条**光滑简单**闭路且至少一条模二非零。\
   - **结论中 `ClosedGeodesic` 的度量刻画**：`HasShortBasis` 输出的 `ClosedGeodesic M` 在 [Target.lean](../Lean/BKP/Target.lean) 中定义为跨接缝 `circleGap` 局部实现距离的常速有限正长闭路，未在结构体字段中直接写出 $C^\infty$ 光滑性与 $\nabla_{\dot\gamma}\dot\gamma = 0$。结合 `Diagonal.diagonal_smooth M`、[Rounding.lean](../Lean/BKP/Rounding.lean) `flatten`（径向局部逆 $Q$ 为 $C^\infty$）与 [PairMetric.lean](../Lean/BKP/PairMetric.lean) `SmoothSquare.normal_form`（$D(\mathrm{run}\ c\ s\ 1\ t) = Q(t\cdot v)$），每个 `ClosedGeodesic M` 的周期延拓在流形上确为处处 $C^\infty$ 的经典闭测地线；若需在目标层面显式呈现光滑测地线微分方程，仍属可补的等价翻译引理。

---

## 三、实质边界与剩余风险盘点

1. **厚曲面特例与主猜想的距离**：`thick_surface` 仅覆盖 $\mathrm{sys}_2(M) \ge \sqrt{A/b}$ 的无短缝曲面（常数 $33 L_b$）。含短非平凡颈（$\mathrm{sys}_2(M) < \sqrt{A/b}$，如大长宽比扁平环面或细柄曲面）的一般情形仍需切开封帽、平滑比较度量 $g_0 \le g \le \frac{21}{20}g_0$ 及分区树带角点子曲面组装；同文件 `Seam.MaxSystem.short_in_complement`（50 行）已用 `Diagonal.diagonal_smooth M` 闭合了极大短缝补集内短圈的同调归属，但其上游模块 `BKP.Seams`、`BKP.SmoothGeometry`、`BKP.Assembly`、`BKP.Area` 不在本次 11 个可读文件范围内。
2. **下游接口可进一步消解**：[PairMetric.lean](../Lean/BKP/PairMetric.lean) `surface_pair_of_claim`（1306 行）仍把 `(hreg : DiagonalC2 M ∨ ...)` 列为显式前提，现已可由 `Or.inl (Diagonal.diagonal_C2 M)` 直接消去，仅剩模二交形式 `Intersection M` 与可定向秩 `2*g` 待闭合。
