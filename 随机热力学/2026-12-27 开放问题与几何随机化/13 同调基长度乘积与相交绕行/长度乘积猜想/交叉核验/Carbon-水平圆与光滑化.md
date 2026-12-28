# 引理 8–11：短图细分、单侧圆角光滑化与正则水平圆核查

本报告严格依据 [bkp-expanded.tex](../bkp-expanded.tex) 及 [Lean/BKP](../Lean/BKP/) 下的 [Segments.lean](../Lean/BKP/Segments.lean)、[Rounding.lean](../Lean/BKP/Rounding.lean)、[LineInterior.lean](../Lean/BKP/LineInterior.lean)、[LineCircle.lean](../Lean/BKP/LineCircle.lean)、[LevelArcs.lean](../Lean/BKP/LevelArcs.lean)、[SmoothGeometry.lean](../Lean/BKP/SmoothGeometry.lean)、[TraceSmooth.lean](../Lean/BKP/TraceSmooth.lean) 撰写，严格区分“已有断言有误”、“新增条件尚未从流形公理证出”与“限定范围外的上游依赖”。

---

## 一、`Rounding.surface_simple_loops` 与单侧圆角修补的反例检验（引理 11）

**结论**：[Rounding.lean](../Lean/BKP/Rounding.lean) 中以单侧过渡函数替代手稿 §4.3 `Lemma 11`（`lem:simple`）局部图卷积的构造**在数学上无漏洞**，输出对象完整满足手稿对开集 $U$ 内光滑简单闭路的要求。以下为五类极端退化企图及其失败的精确原因：

1. **输出类型是否忠实对应手稿“$U$ 内光滑简单闭路”**\
   `SmoothSimple (Subtype.val : ↥U → M)` 要求路径 `path : Path base base` 取值于子空间 `↥U`（故 `surface_simple_loops` 的同调等式在 `H1 F₂ ↥U` 而非仅在 $H_1(M;\mathbb F_2)$ 中成立），同时具备 `InjOn path (Ico 0 1)` 与对一切 $t\in\mathbb R$ 的 `ImmersedAt (Subtype.val ∘ run path) t`。`SmoothSimple.embedding`、`contMDiff` 与 `velocity_ne_zero` 已证其诱导商圆 $\mathbb R/\mathbb Z \to U$ 的拓扑闭嵌入，且在环境流形 $M$ 上处处 $C^\infty$、切速度非零，与微分拓扑中的光滑嵌入圆等价。此外，常值闭路在 $0$ 与 $1/2$ 取同值，不满足 `InjOn _ (Ico 0 1)`，故 `SimplePolygon` 天然排除退化单点圈。

2. **急转弯（夹角 $\to \pi^-$）与 $180^\circ$ 折返尖刺的速度下界及长度误差**\
   单侧剖面为 $\gamma(t) = t u + a(t)(v-u)$，其中 $a(t) = t\,\mathrm{smoothTransition}(2t/\delta)$。当进入速度 $u$ 与离开速度 $v$ 构成近 $180^\circ$ 急弯时，虽然在 $t\approx \delta/4$ 处 $a'(t)$ 可大于 $1$（使 $u$ 分量系数 $1-a'(t)$ 变负，几何轨迹先穿过原顶点 $(0,0)$ 沿 $u$ 方向微幅过冲再弯回射线 $t v$），但只要不发生精确反向（$-u \neq c v, c>0$），单位化角平分方向泛函 $L = \langle \|u\|^{-1}u + \|v\|^{-1}v, \cdot\rangle$ 即满足 $L(u)>0, L(v)>0$。在 $L(u)\le L(v)$ 朝向下，
   $$L(\gamma'(t)) = L(u) + a'(t)\big(L(v)-L(u)\big) \ge L(u) > 0 \quad (\forall t\in\mathbb R),$$
   故一方面 $\gamma'(t)$ 绝不为零（无停点或尖点），另一方面 $L\circ\gamma$ 严格递增（`Bend.injective`），过冲弧在平面径向坐标内绝不自交；与闭路其余远端部分的碰撞则由紧性隔离引理 `Simple.isolate` 通过选取 $K\delta < \varepsilon$ 排除。又 $180^\circ$ 精确折返（$-u = c v, c>0$）意味着 `view p a (-s) = view p a (s c)`，已被输入多边形的单射性在 `corner_exists`（719–731 行）中反证排除。长度上，虽然急弯使单顶点 Lipschitz 常数 $K(u,v)$ 增大，但 `make_patch` **先对固定顶点定出 $K$，再取 $\delta < \tau/K$**，由齐次缩放 $\gamma_\delta(t) = \delta\gamma_1(t/\delta)$ 保证新增弧长 $\le K\delta < \tau$。

3. **逆向顶点（进入比离开快，包括共线变速节点 $v = c u, 0<c<1$）**\
   `Path.trans` 的二叉树拼接会使相邻测地段具有不同参数速度，故即便几何共线（$c\neq 1$）亦非参数光滑点。当 $L(v) < L(u)$ 时，`Bend.orient` 走右分支 `Forward (-v) (-u)`，`repair`（1231–1248 行）先将整条闭路反向为 `p.symm`，在 `-a` 处作正向单侧修补得 `q`，再取 `q.symm`（模二同调中反向不改同调类 `loop_reverse`，且 `Pending.reverse`、`Simple.reverse` 均对反向封闭）。

4. **基点与周期接缝 $0 \equiv 1$**\
   因 `smoothTransition` 在 $(-\infty,0]$ 恒为零，$a(t)$ 在 $t=0$ 处无穷阶平坦：$\gamma(t) = t u$ 对一切 $t\le 0$ 精确成立，特别地 **$\gamma(0)=0$ 恰好穿过原顶点而不移动顶点位置**。若待修补顶点恰为基点 $a=0$，正向修补改在 $(0,\delta)\subset [0,1)$ 内，反向修补经 `q.symm` 后改在 $(1-\delta,1)\subset (0,1]$ 内，两端点 `q 0 = q 1 = x` 始终不动（保留原基点）；跨接缝的光滑性由周期延拓 `run` 在 `(-r,r)` 上与 `C.dec ∘ profile` 局部相等（`Changed.local_eq`）直接保证。若顶点在 $a \in (0,1)$ 靠近 $1$，则 `Patch.room` 强制 $a+\delta < 1$，补丁绝不跨过接缝。同调保持在 `repair_right` 中通过 `small_loops_on`（作用于开子空间 `↥U`）控制新旧局部弧长之和 $< \rho$，使差圈在 `H1 F₂ ↥U` 中为零。

---

## 二、短图交叠段与正则水平圆参数化对照（引理 8–10）

1. **短图交叠段与孤立点（[Segments.lean](../Lean/BKP/Segments.lean) 对照 `Lemma 10 = lem:segments`）**\
   - **反例企图（球面对径半经线二边形与反向部分重叠）**：在圆球面 $S^2$ 上取连接南北极 $N,S$ 的两条不同半经线 $p,q$，二者均为距离极小段，但交集 $\{N,S\}$ 不连通（非单一闭区间）。`Segments.intersection`（384 行）与手稿第 499 行完全一致地将“无公共内点时交集 $\subseteq \{x,y\}$”单列：因所有原段端点均收入全局标记集 `F`（`finite_marks`），开空档 `Gap` 内无交点，抽象实现 `Geometric.Realization` 构成合法的平行双边嵌入二边形，`Trails.peel` 亦正确抽出简单圈。若两段共享某一段的一个内点 `u ∈ Ioo 0 1`，`agree_subpaths` 利用原段向两侧之一的严格延伸锚点调用局部非分支性 `NonBranching`，即使另一端点落在共轭迹/截迹上仍迫使中间子弧逐参数重合（`equal_or_reverse` 处理同向与反向重叠）。\
   - **常值段与去重**：常值段 `a i = b i` 的 `Schedule.n = 0`，仅在 `marks` 中保留顶点（允许孤立点），`Subdivision.homeomorph` 严格证明了抽象胞腔商空间与输入像并集同胚，且 `chain_sum` 对任意交换环 `R`（含 $\mathbb Z$ 与 $\mathbb F_2$）保持奇异链类、去重后总长不增。

2. **正则水平的紧性、圆分解与弧长（[LineInterior.lean](../Lean/BKP/LineInterior.lean)、[LineCircle.lean](../Lean/BKP/LineCircle.lean)、[LevelArcs.lean](../Lean/BKP/LevelArcs.lean)、[TraceSmooth.lean](../Lean/BKP/TraceSmooth.lean) 对照 `Lemma 8 = lem:ball`）**\
   紧曲面 $M$ 上光滑函数 $f$ 的水平集 $K = f^{-1}(t)$ 为闭集故紧（含空水平集 $n=0$ 的平凡情形）。正则水平上 `Coarea.finite_arcs` 用子浸没竖直截口给出局部嵌入弧及冻结度量的 $2\sqrt{G_{zz}}$-Lipschitz 有限 $\mu_H^1$ 上界；`Charts.circles` 纯用局部弧端点有限标记集的最大无重延长与 `Charts.no_end` 拓扑封口，将 $K$ 分解为有限条互不相交的 `[0,1)` 单射闭路 `q j`。虽然 `q j` 由 `Path.trans` 拼接而在接点处并非光滑参数化，但由 `Coarea.simple_length`（`[0,1)` 单射闭路的 `Path.length` 恒等于像集 $\mu_H^1$），各分支长度有限且总和精确等于与参数化无关的黎曼一维测度 $(\mu_H^1).\mathrm{real}(f^{-1}(t))$，而 `Ball.SectionData` 的距离双弧下界与模二同调类仅需连续可求长闭路，故与手稿光滑水平圆严格等价。`TraceSmooth.trace_differentiable` 亦在 `DiagonalC2 M` 下补齐了 $f$ 沿极小基圈（含接缝）的可微性。

---

## 三、厚情形最终结论的隐含附加条件与剩余缺口盘点

**未发现上述七个文件中已有定理断言存在数学错误**，但对照 `Target.SurfaceClaim` 的纯黎曼流形类型类假设，厚情形及引理 8–11 仍包含**新增未证条件**与**上下游缺口**：

1. **隐含附加条件（在光滑黎曼曲面上为真，但尚未从流形公理证出）**\
   - **`Pair.DiagonalC2 M`**（对角线邻域内距离平方 $d_g^2$ 在局部图中 $C^2$）：显式出现在 `SmoothGeometry.Ball.area_of_diagonal`（引理 8）、`LevelArcs.Ball.core_of_diagonal`（引理 9）、`Segments.surface_nonBranching`（引理 10）以及**厚情形主定理 `SmoothGeometry.short_basis_thick`**（120 行，常数 $33 L_b$）的前提中。\
   - **`Rounding.DiagonalSmooth M`**（对角线邻域内 $d_g^2$ 为 $C^\infty$）：`Rounding.surface_simple_loops`（引理 11）为保证法向解码映射 `C.dec` 光滑，将 `DiagonalC2 M` 进一步升级为 `DiagonalSmooth M`。\
   - **厚情形收缩假设的细微差异**：`short_basis_thick` 直接假设**任意连续闭路** `p : Path x x` 的非零模二类长度 $\ge \sqrt{A/b}$。而在手稿主证明中，无短缝情形（$k=l=0$）仅直接知道“不存在长度 $<1$ 的**光滑简单**模二非零闭路”；要由此推出全体连续闭路的 `UnitSystole`（手稿命题 15），必须调用引理 11（`surface_simple_loops`），从而需要更强的 `DiagonalSmooth M`。

2. **已闭合项与仍存在的缺口**\
   - **本次范围内已闭合**：[SmoothGeometry.lean](../Lean/BKP/SmoothGeometry.lean) `Coarea.tree_of_weight`（149 行）已显式加入 `(hc : ContinuousOn w (F : Set M)ᶜ)` 并借上游模块闭合了带极点奇权的分区树集合构造；`TraceSmooth` 与 `LevelArcs` 已将引理 8–9 的水平圆分类、沿圈可微性与光滑距离逼近（上游 `BKP.CoareaApprox`）汇总至单条件 `DiagonalC2 M`。\
   - **限定只读范围外的上游依赖（不作错误判定）**：`BKP.PairMetric`（`DiagonalC2` 变分工具）、`BKP.IntersectionNormal`（`geodesic_flat`）、`BKP.CoareaApprox`（引理 5 光滑距离逼近的实现）、`BKP.CoareaMotionTree`（`Motion.region_arcs`）、`BKP.CoreIntegral`。\
   - **通向完整 `SurfaceClaim` 仍缺的几何手术环节**：(i) 从 Mathlib 的 `IsContMDiffRiemannianBundle` + `IsRiemannianManifold` 证出 `DiagonalSmooth M`（从而消去 `DiagonalC2 M`）；(ii) 引理 12（`lem:trans` 相对赤道领圈的横截微扰）、§4.4 沿极大短缝族切开封帽与度量平滑 $g_0 \le g \le \frac{21}{20}g_0$（引理 13–14、命题 15）；(iii) 将 `tree_of_weight` 输出的开集拓扑边界衔接为带角点紧子曲面与分段光滑简单闭路，以接入 §5–§6 的双侧/整格组装。
