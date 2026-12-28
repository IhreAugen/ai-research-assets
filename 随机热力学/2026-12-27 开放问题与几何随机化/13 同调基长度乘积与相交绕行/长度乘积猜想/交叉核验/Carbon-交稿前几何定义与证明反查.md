# 交稿前反驳式终审报告：几何亏格、有向交数、原猜想量词对齐与脆弱几何步骤反例测试

**审查范围**：43 页修订稿 [bkp-expanded.tex](../bkp-expanded.tex)（共 1392 行），以及 [Original.lean](../Lean/BKP/Original.lean)、[GeometricConjecture.lean](../Lean/BKP/GeometricConjecture.lean)、`Genus*.lean`（[GenusCut.lean](../Lean/BKP/GenusCut.lean)、[GenusRank.lean](../Lean/BKP/GenusRank.lean)、[GenusRankCircle.lean](../Lean/BKP/GenusRankCircle.lean)、[GenusRankBridge.lean](../Lean/BKP/GenusRankBridge.lean)）、`SignedGeometric*.lean`（[SignedGeometricLocal.lean](../Lean/BKP/SignedGeometricLocal.lean)、[SignedGeometricSum.lean](../Lean/BKP/SignedGeometricSum.lean)、[SignedGeometricChart.lean](../Lean/BKP/SignedGeometricChart.lean)、[SignedGeometric.lean](../Lean/BKP/SignedGeometric.lean)）及其直接数学依赖（[Statement.lean](../Lean/BKP/Statement.lean)、[CanonicalSurface.lean](../Lean/BKP/CanonicalSurface.lean)、[Koszul.lean](../Lean/BKP/Koszul.lean)、[DistanceGerm.lean](../Lean/BKP/DistanceGerm.lean)、[DistanceSlope.lean](../Lean/BKP/DistanceSlope.lean)、[VelocityField.lean](../Lean/BKP/VelocityField.lean)、[ExampleProjective.lean](../Lean/BKP/ExampleProjective.lean)、[ExampleProjectiveRank.lean](../Lean/BKP/ExampleProjectiveRank.lean)、[ExampleProjectiveMetric.lean](../Lean/BKP/ExampleProjectiveMetric.lean)、[ExampleProjectiveBase.lean](../Lean/BKP/ExampleProjectiveBase.lean)、[IntersectionSpan.lean](../Lean/BKP/IntersectionSpan.lean)、[SignedForm.lean](../Lean/BKP/SignedForm.lean)、[SignedRead.lean](../Lean/BKP/SignedRead.lean)、[SignedExchange.lean](../Lean/BKP/SignedExchange.lean)、[SignedJacobian.lean](../Lean/BKP/SignedJacobian.lean)、[SignedPotential.lean](../Lean/BKP/SignedPotential.lean)、[SignedRibbon.lean](../Lean/BKP/SignedRibbon.lean)）。本报告仅引用实际读到的声明名与原文短句。

---

## 一、总体判定与问题分级总表

**核心结论**：在 43 页新稿与上述新增 Lean 模块中，**未发现推翻或削弱主结论（Theorem 1 `thm:main`、Corollary 2 `cor:pair` 及对 BKP Conjectures 1.6 / 3.2 / 3.9 的有效域刻画）的真实逻辑缺口**。几何切割亏格 $g$、实际可实现切割数集合 $\{0,\dots,g\}$、模二与整同调秩的偶性 $b=2g$、同一对简单闭测地线的有向交数 $+1$ 与正局部速度行列式，以及 Levi-Civita 协变加速度为零均已闭环衔接。

按挑剔审稿人标准，将排查出的问题、边界差异与待保留不确定性分为三级：

| 级别 | 编号与位置 | 问题性质概述 | 是否影响主结果？ |
| :--- | :--- | :--- | :--- |
| **A 级（致命逻辑漏洞）** | 无 | 未发现任何可构造出主命题反例或使 Lean 声明空真的缺口。 | — |
| **B 级（纸面局部推理论述瑕疵 / 跳步）** | **B1**：[bkp-expanded.tex](../bkp-expanded.tex) 附录 A.1 第 1120 行<br>**B2**：[bkp-expanded.tex](../bkp-expanded.tex) §1.2 第 103 行、§6 第 861 行、附录 A.1 第 1123 行、附录 B.2 第 1176 行<br>**B3**：[bkp-expanded.tex](../bkp-expanded.tex) §6.1 引理 20 第 883 行<br>**B4**：[bkp-expanded.tex](../bkp-expanded.tex) 推论 2 第 73 行 vs 第 1048 行 | **B1**：极大割圈族反证引用了逆命题而非正命题（方向写反）。<br>**B2**：可定向（$\Omega\ne 0$）蕴涵任意光滑嵌入圆双侧（法丛返回号 $+1$，从而模二自交为 $0$）在纸面未写明两行连续性补证；第 103 行并列两套偶性论证易被误读为循环。<br>**B3**：由沿极小段导数 $(f\circ p_e)'(s)>0$ 推 $df(x)\ne 0$ 与横截性隐式前向依赖 §7.1 的内点光滑性。<br>**B4**：推论陈述写“定向两曲线得 $+1$”，证明与 Lean 通过“互换两曲线顺序”实现 $+1$。 | **均不影响主结果**（均可在纸面用 1–2 句补齐，且对应步骤在 Lean 中均已严格证出）。 |
| **C 级（原文献与外部标准定义的保留不确定性）** | **C1**：光滑嵌入割圈 vs 拓扑（非光滑）Jordan 割圈及把柄分类<br>**C2**：BKP 猜想 3.9 印刷对数因子记号（$\log(2g)$ vs $\log(g+1)$）<br>**C3**：`Original.Equation` 中局部速度场延拓的存在量词 `∃ X` vs 全称量词 `∀ X` | **C1**：Lean 仅对光滑嵌入圆定义切割数 `Genus.circleCounts M`，未形式化野生拓扑闭曲线切割及闭曲面把柄分类定理。<br>**C2**：离线审查无法核查 arXiv:1810.08058 第 19 页印刷式究竟写 $\log(2g)$ 还是 $\log(g+1)$（但两者对一切 $g\ge 1$ 常数等价）。<br>**C3**：`Equation` 采用 `∃ X` 表述协变导数为零（链式法则保证其与延拓选取无关，且 `Koszul.zero_acceleration` 已证 `∀ X`）。 | **均不影响主结果**（数学等价或属明示免分类路线）。 |

---

## 二、五大指定核心链条的反驳式核查

### 2.1 几何亏格、实际切割数与偶性 $b = 2g$ 的衔接（`Genus*.lean` vs 附录 A.1）

1. **无度量污染的纯光滑切割数定义**：
   - 在 [GenusRankCircle.lean](../Lean/BKP/GenusRankCircle.lean) 中，`BKP.Genus.SmoothEmbedding`（第 27–31 行）对 $f : \mathrm{AddCircle}(1) \to M$ 仅要求 `Topology.IsClosedEmbedding f`、周期展开 `period f : ℝ → M` 满足 `ContMDiff L J ∞ (period f)` 以及处处非零速度 `∀ t : ℝ, mfderiv L J (period f) t 1 ≠ 0`；实际切割数集合
     ```lean
     def circleCounts (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M] : Set ℕ :=
       {n | ∃ f : Fin n → C₁ → M, (∀ i, SmoothEmbedding (f i)) ∧
         Pairwise (fun i j => Disjoint (range (f i)) (range (f j))) ∧
         IsConnected (⋃ i, range (f i))ᶜ}
     ```
     **完全不依赖黎曼度量、路长有限性、奇异同调或交形式**。空族 $n=0$ 时补集为 `univ`，由 `[ConnectedSpace M]` 自动属于 `circleCounts M`。
   - 在 [GenusRankBridge.lean](../Lean/BKP/GenusRankBridge.lean) `BKP.Genus.ranks`（第 28–45 行）中，证明仅在**内部**调用 `ExampleProjective.makeMetric M`（利用紧 Hausdorff 流形上光滑正定对称双线性型锥的凸性与单位分解构造光滑张量）与 `CanonicalSurface.metric M`，随后由 `SmoothEmbedding.finite`（连续速度在紧区间 $[0,1]$ 上可积自动给出 `h.path.length ≠ ⊤`）建立 `circleCounts_eq : circleCounts M = counts M`。因此外部调用者无需提供任何辅助度量。
   - **重参数化陷阱排查**：在 [GenusRank.lean](../Lean/BKP/GenusRank.lean) 中，`Saturated A`（第 40 行）写为 `Independent A ∧ ∀ c : Seam.Loop M, c ∉ A → ¬ Independent (insert c A)`。若取 $A$ 中某圈 $d$ 的不同参数化 $c \notin A$，因 `Seam.carrier c = Seam.carrier d` 非空，`insert c A` 违反 `PairwiseDisjoint Seam.carrier`，从而自动满足 `¬ Independent (insert c A)`，绝不会因参数化不同而误判饱和性。

2. **实际切割数完整区间与偶性的严格导出**：
   - [GenusCut.lean](../Lean/BKP/GenusCut.lean) `independent_iff_connected`（第 181 行）对任意两两不交有限光滑单圈族 $A$（不加长度上界、不要求可定向）证出：
     $$\text{模二同调类线性无关} \iff \text{开补集 } M \setminus \bigcup_{c\in A}\mathrm{im}(c) \text{ 连通}.$$
   - 当 `Orientable M` 成立时，[GenusRank.lean](../Lean/BKP/GenusRank.lean) `Saturated.lagrangian`（第 157 行）证出任何包含极大独立割圈族 $A$ 均满足拉格朗日等式
     $$\mathrm{interiorImage}\, A = \mathrm{span}\, A = (\mathrm{surfaceForm}\, M).\mathrm{orthogonal}(\mathrm{span}\, A),$$
     遂由 `surfaceForm_nondegenerate` 在 `Saturated.rank`（第 166 行）直接导出 `modTwoRank M = 2 * A.card`（无需借道整系数同调！）。
   - [GenusRankBridge.lean](../Lean/BKP/GenusRankBridge.lean) `ranks` 与 `betti_iff`（第 28、48 行）最终在 Mathlib 奇异同调函子下一次性给出：存在 $g \in \mathbb{N}$ 使得
     $$\mathrm{betti}\, M = 2g,\quad \mathrm{Module.finrank}\,\mathbb{Z}\,(H\,\mathbb{Z}\,M) = 2g,\quad \mathrm{circleCounts}\, M = \mathrm{Iic}\, g = \{0,1,\dots,g\},$$
     且 `betti M = 2 * g ↔ IsGreatest (circleCounts M) g`。实际切割数与同调半秩、奇偶性完全吻合。

3. **发现的纸面论述瑕疵（B1 与 B2）及短补证**：
   - **【B1：附录 A.1 第 1120 行正逆方向误引】**：
     原文第 1118 行先证正方向 *“We have proved that mod-two independence implies connected complement and then $G=P^\perp$.”*，再证逆方向 *“Conversely, if the complement is connected, ... Pairing with these test loops proves independence.”* 随后第 1120 行对补集连通的包含极大族写道：
     > *“By maximality each such circle has class in $P$, since otherwise it could be added by the converse just proved.”*

     **反查指正**：这里合格族（eligible family）按**补集连通**定义。已知极大合格族 $A$ 补集连通，先由逆方向知 $A$ 模二独立；若补集中某光滑单圈 $c$ 满足 $[c] \notin P$，则 $A \cup \{c\}$ 两两不交且**模二独立**。要导出 $A \cup \{c\}$ 仍为合格族（即**补集连通**）从而与 $A$ 的包含极大性矛盾，必须使用的是第 1118 行的**正方向**（模二独立 $\Rightarrow$ 补集连通），而非 *“the converse just proved”*。
     **短修正**：将第 1120 行 `by the converse just proved` 改为 `by the equivalence just proved`。
   - **【B2：可定向蕴涵法丛返回号 $+1$ 的两行补证与偶性双路线说明】**：
     原文 §6 第 861 行（*“Now assume $S$ is orientable. Then every seam is two-sided”*）、附录 A.1 第 1123 行（*“The last inclusion uses disjointness and alternation”*）与附录 B.2 第 1176 行均直接使用“存在处处非零连续交替二形式 $\Omega$ $\Rightarrow$ 任意光滑嵌入圆 $c$ 有双侧管带（法向绕一圈返回自身而非反向）”。在 Lean 中这由 `AreaForm.band_sign` 严格证明，建议在附录 B.2 第 1176 行补一句话：
     > **短补证**：沿周期为 $1$ 的光滑嵌入圆 $c(s)$ 取连续单位法向量场 $n(s)$（$s\in[0,1]$），则 $n(1)=\sigma n(0)$（$\sigma\in\{\pm 1\}$）且 $\dot c(1)=\dot c(0)$；因 $s\mapsto \Omega(\dot c(s),n(s))$ 在连通区间 $[0,1]$ 上连续且处处非零，首尾同号迫使 $\sigma=+1$，故管带必为双侧，附录 A 第 1101 行的带状矩形计算即给出模二自交 $[c]\cdot[c]=0$。

     同时，§1.2 第 103 行先后写出 `Appendix A.1 proves b = 2g` 与整基反对称矩阵行列式 $\det K = (-1)^b \det K$ 迫使 $b$ 为偶数；这两套偶性证明在逻辑上彼此独立（附录 A.1 纯在 $\mathbb{F}_2$ 上由 $P^\perp = P$ 给出 $b = 2\dim P$，不依赖附录 C 的整同调自由性），不存在循环。

---

### 2.2 同一对曲线的有向交数、横截性与几何定向（`SignedGeometric*.lean` & `GeometricConjecture.lean`）

1. **同一有序对 $(c, d)$ 的绑定核查**：
   在 [GeometricConjecture.lean](../Lean/BKP/GeometricConjecture.lean) `BKP.Original.GeometricPair`（第 160–176 行）中，对**任意给定**的流形定向 `V : SignedVolume M`，在同一个存在量词 `∃ (c d : ClosedGeodesic M) (s t : I)` 作用域内同时断言了：
   - `Equation c ∧ Equation d`（$1$-周期 $C^\infty$ 常速且 Levi-Civita 协变加速度处处为零）；
   - `Pair.Simple c ∧ Pair.Simple d`（在 $[0,1)$ 上单射，故在 $\mathbb{R}/\mathbb{Z}$ 上为拓扑闭嵌入圆，排除多重覆盖与自交）；
   - `c.path s = d.path t ∧ range c.path ∩ range d.path = {c.path s}`（几何像集有且仅有一个公共点，结合简单性知两条圆周各自仅经过该点一次）；
   - `Transverse V c.path d.path ∧ 0 < determinant V c.path d.path s t`；
   - `(∃! B, Counts V B)` 且 `(∀ B, Counts V B → B (loop ℤ c.path) (loop ℤ d.path) = 1)`；
   - `c.path.length.toReal * d.path.length.toReal ≤ (C * Real.log (2*(g:ℝ)))^2 * (area M / g)`（`geometric_pair` 取 $C = 131$）。

2. **抽象交形式与经典几何有向交点计数的唯一等同**：
   - **局部正交点核验**：`determinant V p q u t` 定义为 `V.vol (p u) ![velocity p u, velocity q t]`（[SignedGeometricLocal.lean](../Lean/BKP/SignedGeometricLocal.lean) 第 75 行），其中 `velocity p u` 是周期延拓 `Rounding.run p` 在实参数 $u$ 处的真实切向量（故即使唯一交点恰好落在基点接缝 $s=0$ 或 $s=1$，`SignedGeometricChart.determinant_eq_at` 第 73 行也由周期性保证两侧速度与行列式完全一致）。在任意正向光滑坐标图 $E$（满足 `0 < density V.vol E z`）中，`SignedGeometricChart.chart_det`（第 141 行）证出：
     $$\mathrm{determinant}\, V\, c.\mathrm{path}\, d.\mathrm{path}\, s\, t = \mathrm{density}(V.\mathrm{vol}, E, z)\cdot(v_1 w_2 - v_2 w_1).$$
     因此 `0 < determinant V c.path d.path s t` 严格等价于有序切标架 $(\dot c(s), \dot d(t))$ 在定向 $V$ 下为正定向！此外，`GeometricConjecture.velocity_unit`（第 54 行）严格把 `Pair.lean` 中弧长参数速度 $v$ 还原为一周期参数速度 `velocity c.path s = c.len • v`（因 $c.\mathrm{len} > 0$，数乘正数保持线性无关与正行列式）。
   - **全局双线性形式的唯一刻画**：[SignedGeometric.lean](../Lean/BKP/SignedGeometric.lean) `count_pos_neg`（第 151 行）与 `characterization`（第 173 行）、[GeometricConjecture.lean](../Lean/BKP/GeometricConjecture.lean) `usual_intersection`（第 152 行）证明：在 Mathlib 的整奇异同调群 `H ℤ M` 上，满足“在一切成对横截的光滑简单闭曲线 $(c',d')$ 上取值等于正交点数减去负交点数”的 $\mathbb{Z}$-双线性形式 $B$ **存在且唯一**（因为光滑简单闭曲线张成 `H1 ℤ M`，且任意两条管带可通过一维 Sard 平移 `Ribbon.regular_shift` 在保持整同调类的前提下变为横截）。这从根本上排除了“代码自定义的阶跃势交形式 `V.form` 与拓扑学标准代数交数相差符号或退化核”的任何可能。

3. **细微表述对照（B4）**：
   [bkp-expanded.tex](../bkp-expanded.tex) 推论 2 陈述第 73 行写 *“The curves can be oriented to have algebraic intersection $+1$.”*，而第 1048 行证明末尾写 *“Skew symmetry gives $+1$ after exchanging the circles if necessary.”*（与 Lean `SingleSignPair.bkp_unit_pair` 互换有序对 $(c,d)\mapsto(d,c)$ 一致）。由于 `ClosedGeodesic M` 自带参数化方向，且目标长度界 $\ell(c)\ell(d)$ 关于两曲线对称，固定曲面定向 `V` 后“交换两曲线次序”与“将第二条曲线反向参数化 $t\mapsto 1-t$”在存在量词 `∃ c d` 下完全等价，不影响推论语义。

---

### 2.3 原问题（BKP 1.6、3.2、3.9）与 Lean 量词及几何定义的逐项核对（`Original.lean` & `Statement.lean`）

对照 [Original.lean](../Lean/BKP/Original.lean) 与 [GeometricConjecture.lean](../Lean/BKP/GeometricConjecture.lean)：

1. **量词顺序与曲面类型范围**：
   - `Original.all_ranks`（第 74 行）、`Original.exact_range`（第 87 行）、`Original.conjecture_3_9`（第 135 行）、`Original.geometric_3_9`（[GeometricConjecture.lean](../Lean/BKP/GeometricConjecture.lean) 第 195 行）的顶层量词均为 `∃ C : ℝ, 0 < C ∧ ∀ (M : Type) ...`：常数 $C$ 严格位于曲面 $M$、光滑图册、黎曼度量丛以及秩 $b$（或亏格 $g$）的**最外层**。
   - 流形假设仅要求 `[TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]` 及光滑黎曼丛。其中模型空间 `J = 𝓘(ℝ, Plane)`（全平面无角模型）严格排除带边曲面；`CanonicalSurface.topology_eq`（[CanonicalSurface.lean](../Lean/BKP/CanonicalSurface.lean) 第 53 行）通过 `rfl` 证明由黎曼路径积分诱导的 `MetricSpace M` 与原拓扑完全同一，从而紧致性与度量空间可分性自动蕴涵第二可数性，既无隐藏假设，也未遗漏任何光滑闭连通曲面（宇宙层级固定于 `Type 0` 对基数不超过连续统的第二可数流形不损失任何同构类）。
2. **面积、长度与测地线方程**：
   - **面积**：`area M` 为黎曼距离下的 $\pi/4$ 归一化二维 Hausdorff 测度，且 `Original.geometric_product`（[GeometricConjecture.lean](../Lean/BKP/GeometricConjecture.lean) 第 207 行）与 `Statement.product` / `Statement.pair` 同时捆绑输出 `Statement.AreaFormula M (area M)`，即对**任意**有限可测坐标分块都有密度可积且等于经典局部坐标 Gram 行列式积分 $\sum_i \int_{s_i} \sqrt{\det(g_{ab})}\, dx^1 dx^2$。
   - **长度与 Levi-Civita 方程**：每条输出曲线均满足 `(γ i).path.length = partitionLength M (γ i).path`（黎曼距离有限分割变差上确界）且满足 `Original.Equation (γ i)`（第 35–42 行）：周期 $1$ 的光滑映射 $u$ 处处具有常黎曼速率 `‖mfderiv R₁ J u t 1‖ = c.len > 0`（因而经典弧长积分 $\int_0^1 |\dot u(t)|_g\, dt = c.\mathrm{len} = c.\mathrm{path}.\mathrm{length}.\mathrm{toReal}$），且满足 `leviCivitaConnection J M X (u t) (mfderiv R₁ J u t 1) = 0`。
   - **核查 C3（`Equation` 中的 `∃ X` 是否允许作弊）**：`Equation` 中写 `∀ t : ℝ, ∃ X, ContMDiffAt ... X (u t) ∧ (∀ᶠ s in 𝓝 t, X (u s) = mfderiv R₁ J u s 1) ∧ leviCivitaConnection J M X (u t) (mfderiv R₁ J u t 1) = 0`。若某人试图通过精心挑选曲线外的延拓 $X$ 使非测地线的协变导数碰巧为零，由链式法则：任意两个在 $u(t)$ 处可微且在 $t$ 邻域内沿 $u(s)$ 等于 $\dot u(s)$ 的向量场之差 $W = X_1 - X_2$ 满足 $W(u(t)) = 0$ 且 $(W^k \circ u)'(t) = 0$，故在局部坐标下 $(\nabla_{\dot u(t)} W)^k(u(t)) = \sum_i \dot u^i(t)\partial_i W^k(u(t)) + \sum_{i,j}\Gamma^k_{ij}\dot u^i(t) W^j(u(t)) = (W^k\circ u)'(t) + 0 = 0$。即该值与延拓 $X$ 的选取绝对无关（且 [Koszul.lean](../Lean/BKP/Koszul.lean) 第 98 行 `GeodesicODE.zero_acceleration` 实际已证出对**任意**可微局部延拓 `X` 全称成立）。
3. **有效域边界与 $b=1$ 印刷反例**：
   - `Original.printed_false`（第 103 行）与 `Original.exact_range`（第 87 行）借助 [ExampleProjective.lean](../Lean/BKP/ExampleProjective.lean) 中直接从三个仿射坐标图和奇异链原函数构造的 $\mathbb{RP}^2$（`betti X = 1`），无公理地证明：印刷式 $(C\log b)^b(A/b)^{b/2}$ 在正秩范围 $E \subseteq \mathbb{Z}_{>0}$ 上有统一正常数 $C$ **当且仅当 $1 \notin E$**（`¬ allowed 1`）；而将 $\log b$ 换为 $\log(2b)$（或 $\log_2(2b)$）后，`Original.all_ranks` 对一切 $b \ge 1$ 统一成立。
4. **保留不确定性声明（C1 与 C2）**：
   - **C1**：Lean 中的几何亏格定义为光滑嵌入圆最大不分离切割数 `IsGreatest (Genus.circleCounts M) g`（与 `betti M = 2 * g` 互推）。它没有另行证明“允许非光滑连续拓扑嵌入圆 $S^1 \hookrightarrow M$ 时最大切割数不变”以及“闭可定向光滑曲面必微分同胚于 $g$ 个环面的连通和 $\#_{i=1}^g \mathbb{T}^2$”（原稿第 1057、1124 行已如实声明 *“No classification of surfaces by handles enters the argument”*）。在光滑黎曼几何语境下，同调半秩 $b_1/2$ 与光滑 Riemann 割圈数已是亏格的标准等价定义。
   - **C2**：因本次审查严禁联网且仅读本地指定目录，无法核对 BKP 原文（arXiv:1810.08058 第 19 页）Conjecture 3.9 印刷式对数项写作 $\log(2g)$ 还是 $\log(g+1)$（原稿第 73 行写 *“In the notation of Conjecture 3.9 of [1], their product is at most $(131\log(2g))^2 A/g$”*）。但对一切整数 $g \ge 1$，恒有 $g + 1 \le 2g \le (g + 1)^2$（在 $g=1$ 时 $2g = g+1 = 2$），故
     $$\log(g+1) \le \log(2g) \le 2\log(g+1)\qquad(\forall g \ge 1).$$
     无论原文印刷哪一种，`∃ C > 0` 的真假与全部量词范围（含 $g=1$ 端点）均完全不变（若需换成 $\log(g+1)$，仅把常数 $131$ 放大至 $262$ 即可）。

---

## 三、全稿最脆弱几何步骤的反例构造尝试与防御机制核验

### 3.1 所选最脆弱步骤：§3.3 引理 4（`lem:tree`）跨尺度边界内缩 $U_v(\delta) = \bigcap_{\phi\in\Phi_v}\{\phi > h_v\delta\}$ 的拓扑稳定性与奇异权重周长收敛

在 [bkp-expanded.tex](../bkp-expanded.tex) 第 329–361 行（*Moving the boundaries* 与 *Why the weighted perimeters converge*），证明将分区树每个非根节点 $v$（深度 $h_v \ge 1$）的历史胞腔 $V_v = \bigcap_{\phi\in\Phi_v}\{\phi > 0\}$（其中 $\phi = \pm(f_i - t R_j)$ 跨越不同尺度 $j$ 与不同终端 $i$）同步向内收缩为 $U_v(\delta) = \bigcap_{\phi\in\Phi_v}\{\phi > h_v\delta\}$，并断言当 $\delta \downarrow 0$ 时：
1. 对充分小的 $\delta > 0$，$U_v(\delta)$ 保持正则性、两两横截与无三线交点，边界仍为有限条互不相交的分段光滑简单闭曲线；
2. 带奇异权重 $w = (\sin\theta)^{-1}$（在极点集 $F$ 处发散到 $+\infty$）的加权周长满足 $|\partial U_v(\delta)|_w \to |\partial V_v|_w$。

这是全篇最脆弱的几何环节：稍有不慎，跨尺度约束在 $\delta > 0$ 时会发生共梯度碰撞，或单个非横截接触点在 $\delta > 0$ 时碎裂出无穷多个连通分支与额外周长。以下构造两个具体反例企图逐一施压检验：

### 3.2 反例企图一：光滑正则水平集仅含单点相切时，内缩胞腔 $U_v(\delta)$ 碎裂为无穷多分支的显式 $C^\infty$ 反例

**构造**：考虑平坦圆柱面 $(\mathbb{R}/4\mathbb{Z}) \times \mathbb{R}$（局部坐标 $(x,y) \in [-1,1]^2$，权重 $w \equiv 1$），设某节点包含两条约束 $\phi_1 > 0, \phi_2 > 0$：
$$\phi_1(x,y) = y,\qquad \phi_2(x,y) = \frac{1}{2}\big(f(x) - y\big),$$
其中对 $x \ne 0$ 定义
$$f(x) = e^{-1/x^2}\Big(e^{-1/x^2} + \sin^2\!\big(e^{1/(2x^2)}\big)\Big),\qquad f(0) = 0.$$
检验其正则性：因 $e^{-1/x^2}$ 比 $e^{1/(2x^2)}$ 的一切幂次衰减更快，$f \in C^\infty([-1,1])$ 且 $f^{(k)}(0) = 0$（$\forall k \ge 0$），在 $[-1,1]$ 上 $|f'(x)|$ 有界；进一步缩窄区间或乘小常数后，$|\nabla\phi_1| \equiv 1 \le 3/2$，且 $\partial_y \phi_2 \equiv -1/2 \ne 0$、$|\nabla\phi_2| \le 1 \le 3/2$。因此：
- **在 $\delta = 0$ 时**：$\{\phi_1 = 0\}$ 与 $\{\phi_2 = 0\}$ **处处光滑且无任何临界点**；由于对一切 $x \ne 0$ 有 $f(x) \ge e^{-2/x^2} > 0$，两条零水平集在 $[-1,1]^2$ 内**仅交于唯一一点 $(0,0)$**（交点个数有限！），且 $V_v = \{0 < y < f(x)\}$ 在 $[-1,1]\setminus\{0\}$ 上仅有左右两个光滑开叶（远端闭合后仅含有限条分段光滑边界圆，周长有限）。
- **当开启任意小的内缩 $\delta > 0$（令 $a = h_v\delta > 0$）时**：
  $$U_v(\delta) = \{y > a\} \cap \big\{\tfrac{1}{2}(f(x)-y) > a\big\} = \big\{(x,y) : a < y < f(x) - 2a\big\},$$
  其非空投影恰为 $\{x : f(x) > 3a\}$。考察过渡区
  $$e^{-2/x^2} < 3a < e^{-1/x^2} \iff \frac{1}{\sqrt{\ln(1/(3a))}} < |x| < \frac{\sqrt{2}}{\sqrt{\ln(1/(3a))}}.$$
  在此区间内，每当 $\sin^2(e^{1/(2x^2)}) = 1$ 时 $f(x) > e^{-1/x^2} > 3a$（胞腔非空），每当 $\sin^2(e^{1/(2x^2)}) = 0$ 时 $f(x) = e^{-2/x^2} < 3a$（胞腔断开）！相位 $e^{1/(2x^2)}$ 在该区间上的振荡次数为 $\pi^{-1}\big((3a)^{-1/2} - (3a)^{-1/4}\big) \to +\infty$（当 $a \downarrow 0$）。**即对每一个充分小的 $\delta > 0$，$U_v(\delta)$ 碎裂出随 $\delta\downarrow 0$ 趋于无穷多的连通分支，不再由一致有限张坐标图控制，彻底破坏边界紧一维流形分解！**

**为何原稿与 Lean 成功挡住该反例**：
上述反例之所以爆破，是因为在 $(0,0)$ 处 $d\phi_1 = dy$ 与 $d\phi_2 = -\frac{1}{2}dy$ **共线（非横截）**。原稿第 243–255 行并未仅要求各水平集正则或交点有限，而是对任意两个**不同标签 $i_1 \ne i_2$** 与**任意尺度对 $(j_1, j_2)$** 将二维 Sard 定理用于 $(f_{i_1}^0, f_{i_2}^0) : Y \to \mathbb{R}^2$，在 $\delta = 0$ 时强制所有跨尺度相交处处横截（$df_{i_1} \wedge df_{i_2} \ne 0$），并在第 357 行由此保证每张子浸没图 $\psi_\alpha(0,z)$ 上其余约束取零的 $z$ 仅有有限个且异侧导数非零。

### 3.3 反例企图二：同一标签 $i$ 在不同尺度 $(j_1, j_2)$ 下的共梯度碰撞企图

**审稿人追问**：原稿第 251 行写道 *“For any $a$ distinct labels $i_1,\ldots,i_a$ and any assigned scales... Apply Sard's theorem”*——注意二维 Sard 定理**只能**用于不同标签 $i_1 \ne i_2$！倘若节点 $v$ 的历史 $\Phi_v$ 中同时含有**同一个标签 $i$** 在两个不同尺度 $j_1 < j_2$ 下的异号约束：
$$\phi_1 = t R_{j_1} - f_i > 0,\qquad \phi_2 = f_i - t R_{j_2} > 0,$$
它们的微分 $d\phi_1 = -df_i$ 与 $d\phi_2 = df_i$ **在全曲面上处处线性相关，永远不可能横截**！当 $\delta > 0$ 把两者相向推进为 $\{f_i < t R_{j_1} - h_v\delta\}$ 与 $\{f_i > t R_{j_2} + h_v\delta\}$ 时，两条水平集是否会在某个 $\delta > 0$ 处迎头相撞，重新触发共线奇性甚至产生完整一条重合水平圆？！

**严格定量复核（反例失败的精确阈值）**：
- 若两水平集在某点 $x$ 相遇，则必有 $t R_{j_1} - h_v\delta = f_i(x) = t R_{j_2} + h_v\delta$，即
  $$2 h_v\delta = t(R_{j_1} - R_{j_2}).$$
- 因 $j_1 < j_2 \le J$ 且 $R_j = 2^{-j} R_0$、$t \in [1,2]$、$h_v \le J + 1$，右端满足
  $$t(R_{j_1} - R_{j_2}) \ge 1 \cdot (2 R_{j_2} - R_{j_2}) = R_{j_2} \ge R_J > 0.$$
- 因此，只要取 **$0 < \delta < \dfrac{R_J}{2(J+1)}$**（涵盖在原稿第 359 行 *“for sufficiently small margins. Otherwise a sequence of failures has a subsequence converging in $Y$ to a failure at margin zero”* 的紧致性极限论证中），同标签跨尺度的两条移动水平集便保持正距离分离，交集恒为空集！至于同标签同尺度 $(i,j)$，同号重复已被第 335 行 *“Ignore repetitions”* 剔除，异号 $\{f_i > t R_j\}\cap\{f_i < t R_j\} = \emptyset$ 则不可能出现在含终端的非空树节点历史中；同时各紧水平集 $C = \{\phi = 0\}$ 避开有限极点集 $F$，紧支撑分割统一 $\chi_\alpha$ 将积分严格隔离在距 $F$ 正距离之外，使奇异权重 $w = (\sin\theta)^{-1}$ 在每张矩形图上一致有界连续，控制收敛定理无懈可击。

*(附注：在 §4.5 命题 14 `prop:core` 中，我们还对不可定向曲面上单侧短缝 $\ell_S(\zeta_1) = 0.90 < 1$ 封帽后赤道周长翻倍为 $a = 1.80 > 1$、跨极点子午线长 $0.90$ 与帽外短桥 $0.01$ 拼成 $g$-长度 $< 1$ 的闭路 $p$ 进行了反例测试：若 $[p]\ne 0 \in H_1(Y;\mathbb{F}_2)$，将其子午线段换为赤道半周并推入 $\Int N$ 后恰把与 $\zeta_1$ 的单次横截交点消解为 $S\setminus\zeta_1$ 内长 $<1$ 且同调独立于 $[\zeta_1]$ 的闭路，与短缝系基数极大性矛盾，验证 `prop:core` 在单侧倍周帽下依然严密。)*

---

## 四、给作者的交稿前最小文字微调清单（仅 B1–B3 三处，合计不足 4 行）

若作者希望在保持 Lean 代码零改动的前提下消除纸面仅存的 3 处微小跳跃（B1–B3），仅需在 [bkp-expanded.tex](../bkp-expanded.tex) 作如下单句微调：

1. **附录 A.1 第 1120 行（修复 B1 正逆引用方向）**：
   将 `since otherwise it could be added by the converse just proved.` 改为：
   ```latex
   since otherwise it could be added by the equivalence just proved.
   ```
2. **附录 B.2 第 1176 行（补齐 B2 定向蕴涵双侧带的一句验证）**：
   在 `Parametrize a thin two-sided band around an oriented smooth embedded circle $c$` 前插入一句：
   ```latex
   Along any smooth embedded circle $c$, evaluating $\Omega$ on the tangent and a continuous normal over one lifted period shows that the normal cannot reverse sign on return, so $c$ is two-sided.
   ```
3. **§6.1 引理 20 第 883 行（显式标明 B3 对 §7.1 内点光滑性的调用）**：
   在 `Since the edge minimizes, the derivative of $f\circ p_e$ at $s$ is $2\ell(e)^2(s-a)>0$.` 后补半句：
   ```latex
   Interior smoothness of $p_e$ (Section~\ref{sec:radial}) then gives $df(x)\ne0$ and transversality along $e$.
   ```
