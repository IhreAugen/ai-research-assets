# 整数加强版主定理（`surface_full` 与第 6 节）独立反查报告

本报告在不预设“代码已通过即陈述无误”的前提下，仅依据稿件 [bkp-expanded.tex](../bkp-expanded.tex)（含重写后的第 6 节引理 20）、两份说明文档（[整同调无挠.md](../Lean/整同调无挠.md)、[层状投影.md](../Lean/层状投影.md)）以及本轮指定审阅的 14 个 Lean 文件（[FullTarget.lean](../Lean/BKP/FullTarget.lean)、[SurfaceFull.lean](../Lean/BKP/SurfaceFull.lean)、[IntegralScale.lean](../Lean/BKP/IntegralScale.lean)、[EdgeGauge.lean](../Lean/BKP/EdgeGauge.lean)、[EdgeFrame.lean](../Lean/BKP/EdgeFrame.lean)、[EdgeTransverse.lean](../Lean/BKP/EdgeTransverse.lean)、[EdgeDual.lean](../Lean/BKP/EdgeDual.lean)、[EdgeLift.lean](../Lean/BKP/EdgeLift.lean)、[IntersectionSmoothContours.lean](../Lean/BKP/IntersectionSmoothContours.lean)、[IntersectionIntegralCore.lean](../Lean/BKP/IntersectionIntegralCore.lean)、[IntersectionFree.lean](../Lean/BKP/IntersectionFree.lean)、[CoareaPolarBlocks.lean](../Lean/BKP/CoareaPolarBlocks.lean)、[CoareaPolarPaid.lean](../Lean/BKP/CoareaPolarPaid.lean)、[CoareaPolarCombined.lean](../Lean/BKP/CoareaPolarCombined.lean)），对定理 1 的整数加强版作敌意语义与数学反查。

---

## 一、主定理量词、度量恢复与“同族双基”一致性核查

对照 [bkp-expanded.tex](../bkp-expanded.tex) 定理 1（第 57–64 行）与 [FullTarget.lean](../Lean/BKP/FullTarget.lean) 中的 `FullSurfaceClaim`（第 66–76 行）、[SurfaceFull.lean](../Lean/BKP/SurfaceFull.lean) 中的 `surface_full`（第 55–56 行）：

1. **可定向性定义与标准几何语境一致**：
   `SurfaceOrientable M`（[FullTarget.lean](../Lean/BKP/FullTarget.lean) 第 22–28 行）定义为切丛上存在处处非零的**连续**交替二形式 `vol`。在紧光滑二维流形上，连续处处非零最高次形式的存在性等价于行列式线丛拓扑平凡，亦等价于光滑可定向（紧流形上连续定向截面可由光滑单位分解磨光，或结合黎曼度量归一化为光滑体积形式，即 `SurfaceFull.lean` 第 49 行调用的 `SignedVolume.choose ho`）。这里既无过强假设，也无空真退化。
2. **正秩条件 $b = \mathrm{modTwoRank}\,M > 0$ 与秩的一致性**：
   对闭连通可定向曲面，`IntersectionFree.surface_free` 与 `surface_integral_rank` 已证明 $H_1(M;\mathbb{Z})$ 为有限生成自由阿贝尔群，且 $\operatorname{rank}_{\mathbb{Z}} H_1(M;\mathbb{Z}) = \dim_{\mathbb{F}_2} H_1(M;\mathbb{F}_2) = b$。条件 `0 < modTwoRank M` 在可定向情形恰好排除二维球面 $S^2$（$b=0$），涵盖一切亏格 $g\ge 1$ 的闭连通可定向曲面（此时 $b=2g\ge 2$，常数换算 $64\log_2(2b) < 185\ln b$ 无端点退化）。
3. **面积归一化与原度量恢复无偷换**：
   `IntegralScale.restore_integral`（[IntegralScale.lean](../Lean/BKP/IntegralScale.lean) 第 47–58 行）先由 `surfaceArea_pos` 取正面积，再在缩放度量空间 `Normalized X ha hb`（面积为 $b$）上应用 `normalized_integer`。关键细节在于：`SurfaceOrientable` 仅依赖流形的拓扑与 `ChartedSpace Plane` 结构而不依赖黎曼度量张量，故 `ho : SurfaceOrientable X` 原封不动传递至 `Normalized X ha hb`；`modTwoRank` 为纯奇异同调拓扑不变量；`MetricScale.short_basis_iff` 将闭测地线性质、整同调基与几何平均长度上界同步按因子 $\sqrt{A/b}$ 还原回原度量。
4. **“同一组闭测地线兼作 $\mathbb{Z}$ 基与 $\mathbb{F}_2$ 基”绝未丢失**：
   一个常见形式化陷阱是将 `∃ γ, IsZBasis γ ∧ IsF2Basis γ ∧ Bound γ` 拆成两组各自存在的闭测地线。核查 `HasCommonBasis`（[FullTarget.lean](../Lean/BKP/FullTarget.lean) 第 31–36 行）：存在量词 `∃ γ : Fin b → ClosedGeodesic X` 严格置于**最外层**，要求同一个 $b$ 元闭测地线族 `γ` 同时满足整基、模二基与长度乘积上界。虽然 `full_iff_two_claims`（第 78–89 行）将 `FullSurfaceClaim` 拆为 `SurfaceClaim ∧ IntegralSurfaceClaim`，但其右向蕴含在可定向分支中**并未**使用 `SurfaceClaim` 产出的模二测地线，而是对 `IntegralSurfaceClaim` 产出的那组整数短闭测地线基调用 `common_basis_iff`：利用道路连通空间（由 `riemannian_intrinsic` 给出 `Represent.connectors`）上的系数约化同构 $H_1(X;\mathbb{Z})\otimes_{\mathbb{Z}}\mathbb{F}_2\xrightarrow{\sim} H_1(X;\mathbb{F}_2)$（`CoreIntegral.change_coefficients`），直接证出**该组整数闭测地线基逐项降模二必同时构成 $\mathbb{F}_2$ 基**。这与正文第 63–64、967 行的数学语义完全吻合。

---

## 二、从模二到整数的跨步反查（引理 20、层状符号与行列式）

重点审查第 6 节最容易发生“模二偷换整数”的三个核心跨步：

### 1. 引理 20（`lem:embed`）：为何仅按 $\mathbb{F}_2$ 删边却能保证整同调满射（不会落入奇指数子格）？
- **反例企图**：在亏格 $2$ 曲面 $Y$（$q=4$）上，四个本原整同调类完全可能张成指数为 $3$ 的真子格 $\Lambda\subset H_1(Y;\mathbb{Z})\cong\mathbb{Z}^4$。由于 $3\equiv 1\pmod 2$，$\Lambda$ 降模二后仍是 $H_1(Y;\mathbb{F}_2)$ 的满射同构！引理 20 第一步（正文第 869–870 行，`IntersectionIntegralCore.lean` 第 71 行 `Q.drawing.prune Q.onto`）**仅仅在 $\mathbb{F}_2$ 上**消去边在 $\mathcal{C}=C_1(Y;\mathbb{F}_2)/\partial C_2(Y;\mathbb{F}_2)$ 中的线性关系，使剩余子图 $Q'$ 满足 `Injective (D.graph.pathMap F₂ ...)`。这一模二独立条件凭什么排除像集落入指数 $3$ 子格？
- **阻断机制核查（无偷换）**：
  1. 因 $Q'$ 的边在 $\mathcal{C}$（注意是**模二**一链模边界）中线性无关，固定边 $e$ 的模二坐标泛函可延拓为全曲面上的**模二**泛函 $F : \mathcal{C}\to\mathbb{F}_2$（[EdgeGauge.lean](../Lean/BKP/EdgeGauge.lean) `extension`），局部原函数之差通过 $(-1)^{\Delta}\in\{\pm 1\}$ 定义实线丛 `P : Potential Y Y F₂`。
  2. 沿各边对初段弧求值并在越过 $e$ 的内点 $x=e(s)$（$0<s<1$）后翻转一次，由于 $Q'$ 为嵌入正则图（内点避开顶点，不同边仅在顶点相交，`Geometric.Regular`），且各边在两端点处值皆归零（在 $e(1)$ 处 $1+1=0\in\mathbb{F}_2$），所得局部标号在 $Q'\setminus\{x\}$ 上（含任意度数顶点邻域，由紧性引理 `EdgeGauge.on_edges` 保证）局部常值，仅在 $x$ 处变号一次（`gauge_exists`）。
  3. 在 $x$ 附近取光滑局部横截定义函数 $f$，并在 $Q'$ 的紧余集上叠加紧支于 `{x}ᶜ` 内小圆盘的非负截断函数乘同号截面（[EdgeFrame.lean](../Lean/BKP/EdgeFrame.lean) `signed_cover`），所有非零项在图上严格同号，故图上零点**唯一锁定为 $\{x\}$**，且在 $x$ 的小邻域内截面严格等于 $f$。
  4. 在保护闭集 $K = Q'\cup C$（$C$ 为 $x$ 周围截面已正则的小闭邻域）之外乘以零集恰为 $K$ 的光滑函数后做有限步**平方鼓包** Sard 微扰（[EdgeTransverse.lean](../Lean/BKP/EdgeTransverse.lean) `finish_section`）。平方保证在 $K$（**包括闭邻域边界 $\partial C$**）上截面值与一阶导数均不变，从而零集 $Z(r)$ 在全曲面 $Y$ 上处处是正则一维紧无边子流形。
  5. **模二向整数跃迁的真正枢纽**：[IntersectionSmoothContours.lean](../Lean/BKP/IntersectionSmoothContours.lean) 的 `smooth_loop_at`（不依赖线丛平凡或定向）提取出 $Z(r)$ 中**穿过 $x$ 的那单个连通分支 $\delta_e$**（一条具体的光滑嵌入圆 `Seam.Loop Y`），直接丢弃 $Z(r)$ 在 $Y\setminus Q'$ 中可能存在的其他零圆分支！一旦 $\delta_e$ 作为具体光滑简单闭曲线存在，就**不再使用实线丛 $L_F$**，而是转而在**可定向**曲面 $(Y, V)$ 上赋予 $\delta_e$ 整系数方向，使其与有向测地弧 $e$ 在唯一交点 $x$ 处的局部有向交数为 $+1\in\mathbb{Z}$（[EdgeDual.lean](../Lean/BKP/EdgeDual.lean) `one_edge` 调用 `crosses_of_seam`）。因 $\delta_e\cap Q'=\{x\}$，任意**整系数**图闭链 $w\in Z_1(Q';\mathbb{Z})$ 与 $[\delta_e]\in H_1(Y;\mathbb{Z})$ 的全局整交数只剩 $x$ 处一项，精确等于 $w_e\in\mathbb{Z}$！这从几何拓扑上证明了：只要嵌入图的边在 $\mathcal{C}$ 中模二独立，其整闭链像就绝不可能落入指数 $3$ 的子格。
  6. 随后对秩为 $q$ 的图 $Q'$ 取引理 3 的整圈基（注意 $Q'$ 的边均为非退化最短测地段，无自环边，每个简单圈在标记边上系数为 $\pm 1$），与对应 $[\delta_{e_j}]$ 配对得对角元为 $\pm 1$ 的三角整数矩阵，给出 $H_1(Q';\mathbb{Z})\to H_1(Y;\mathbb{Z})$ 的左逆；因 $H_1(Y;\mathbb{Z})$ 已证为秩 $q$ 自由阿贝尔群，秩 $q$ 直和项的补项自由且秩为 $0$，必为零，整同构完全严密。

### 2. 层状分离圈的四重定向符号与全幺模/分块行列式核查
- **四重定向自洽性（正文第 897、912、919–922 行）**：按外法向在前的标准诱导边界定向逐项手算核实：(i) 沿双侧缝 $\alpha_i$ 切开所得 $N$ 的两条边界投回 $S$ 方向相反；(ii) 半球帽内绕极点 $p$ 的正向小圆 $\gamma_p = \partial B_\varepsilon(p)$ 沿子午线外推至赤道时得到 $\partial(\mathrm{Cap}) = -\partial N$，即两帽同时反转 $N$ 的边界定向，故两极点正向小圆恰投为 $+[\alpha_i]$ 与 $-[\alpha_i]$；(iii) 对分离圈 $C$ 不含基点 $o$ 的闭侧 $\overline{U_C}$ 挖去内部极点集 $D(C)$ 的小圆盘后，挖孔曲面外边界为 $+C$、内孔边界为 $-\gamma_p$，故 $[C]=\sum_{p\in D(C)}[\gamma_p]$，经 $\Pi_*$ 投影精确给出式 `(eq:laminar)` $v(D)_j = \mathbf{1}_{p_j^+\in D} - \mathbf{1}_{p_j^-\in D}$。四处符号严丝合缝。
- **分块矩阵与幺模归约（正文第 948–966 行 vs [CoareaPolarBlocks.lean](../Lean/BKP/CoareaPolarBlocks.lean)）**：正文 $Z_{ij}$（行圈列弦）、$([\alpha_j]\cdot[\Gamma_i]) = E Z^{\mathsf T}$、$U = ([\beta_i]\cdot[\Gamma_j]) = V E Z^{\mathsf T}$ 的矩阵转置次序完全正确（Lean 中 `crossTable` 按 $[\Gamma_i]\cdot[\alpha_j]$ 排成 $Z\operatorname{diag}(\mathrm{sgn})$，恰为正文矩阵的负转置，行列式同为单位）。更值得注意的是，正文第 965 行由 $1 = |\det K| = |\det P|^2|\det K_0|$ 推出 $|\det P|=1$（对应 `IntegralRows.basis` 第 114–119 行），**甚至无需预先知道原曲面整交形式 $K_0$ 的幺模性**——两个整数因子乘积为 $\pm 1$ 自动迫使 $|\det P|=1$ 且 $|\det K_0|=1$。

---

## 三、四类审稿判定与第六节回写建议

### （一）可检验的错漏与陈旧陈述（共 3 处）
1. **文末形式化状态声明已失实（[bkp-expanded.tex](../bkp-expanded.tex) 第 1010 行）**：
   原文仍写着 *"They do not yet give an end-to-end formal proof of Theorem~\ref{thm:main}."* 这与当前 `SurfaceFull.surface_full : FullSurfaceClaim` 已端到端闭合定理 1（模二与可定向整系数双基完整陈述）的事实直接矛盾，应予更新。
2. **第 1.2 节与第 6 节关于整同调自由秩的记号脱节（第 101 行 vs 第 881、965 行）**：
   第 101 行写 *"In particular $H_1(S;\Z)$ is free of rank $2g$ in the orientable case"*，但全篇第 1–6 节从未定义亏格 $g$（直到第 69 行推论 2 与第 7 节才出现 $g$）；随后引理 20 第 881 行直接使用 *"free abelian group $\Hone(Y;\Z)$ of rank $q$"*（即整自由秩等于模二维数 $q$，第 965 行同理使用秩等于 $b$）。第 101 行应改为 *"free of rank $b=\dim_{\F}H_1(S;\F)$ (which equals $2g$ for genus $g$)"*，使引理 20 与第 6.4 节的秩引用直接有据。
3. **引理 20 第 872–875 行在整系数节中未点明 $v_i, u$ 取值于 $\mathbb{F}_2$**：
   第 874 行写 *"On $e$ alone, add one after passing $x$. This gives zero at both endpoints of every edge... prescribe the sign $(-1)^{v_i-u}$"*。由于处于第 6 节（整系数），若读者将 $v_i, u$ 按指数记号习惯理解为整数，则在 $e$ 的终点处 $\lambda([e])+1 = 1+1=2\neq 0$（虽然 $(-1)^2=1$ 仍使符号一致，但“在每条边两端点处皆得零”仅在 $\mathbb{F}_2$ 中成立）。应点明泛函、原函数 $v_i$ 与 $u$ 均取值于 $\mathbb{F}_2$，$(-1)^a$ 表示 $\mathbb{F}_2\to\{\pm 1\}$ 的符号特征。

### （二）需补几句话（哪些 Lean 改写需要写回第六节，哪些不需要）
- **建议写回第六节的三处精炼补充（共约五六句话）**：
  1. **引理 20 截断支集与保护闭盘边界导数（第 876–878 行）**：补半句说明覆盖图余集的有限个小圆盘截断函数**紧支集**均避开 $x$（故其支集并集不交 $x$ 的某开邻域，求和后在 $x$ 附近仍严格等于 $f$，见 [EdgeFrame.lean](../Lean/BKP/EdgeFrame.lean) 第 152–180 行）；并点明保护闭圆盘取在“截面已严格等于 $f$ 的开邻域内”，平方微扰在闭圆盘**边界**上同时保持值与一阶导数不变，确保零圆穿出闭盘边界时仍正则（见 [EdgeTransverse.lean](../Lean/BKP/EdgeTransverse.lean) 第 106–115 行）。
  2. **第 887 行厚核交矩阵 $J$ 幺模性的自足证明**：引理 20 既已给出使 $M_{ab}=[\xi_a]\cdot[\delta_{e_b}]$ 为对角线 $\pm 1$ 三角阵的对偶类 $[\delta_{e_b}]$，将 $[\delta_{e_b}]$ 按整基 $[\xi_a]$ 展开为整数矩阵 $R$ 即得 $M = J R$，从而 $|\det J|=1$（对应 `EdgeLift.det_unit`）。写回这一句后，整个第 6 节在 $Y$ 和 $S$ 上都**完全不再依赖整系数 Poincaré 对偶**！
  3. **引理 21 分段光滑圈 $C$ 的横截交数说明（第 907–908 行）**：补半句说明 $C$ 的有限个角点可在远离横穿小段的圆盘内磨光（引理 11）而不改其模二类与该处唯一交点（或直接引用附录 B.1 的局部侧标记在光滑弧内点处读数）。
- **无需写回第六节的 Lean 等价改写**：
  1. **极点基点 $o=p_0^+$ 与不重标极点的挖孔截断法**（[层状投影.md](../Lean/层状投影.md) 第 20、40–48 行）：Lean 取 $o=p_0^+$（仅相当于固定选取不含 $p_0^+$ 的那一侧定向）并用光滑截断零和公式 `Good.total_zero` 替代挖孔基本链、由全曲面零和 $0=\sum(s_j^++s_j^-)[\alpha_j]$ 导出 $s_j^-=-s_j^+$；纸面取一般基点 $o$ 与挖孔基本链对数学读者更直观且完全严密，无需改写。
  2. **三块基的代数消元顺序**（[CoareaPolarBlocks.lean](../Lean/BKP/CoareaPolarBlocks.lean) 先证 $(\xi,\alpha,\Gamma)$ 为整基再用 $C$ 换掉 $\alpha$，纸面先换为 $\beta$ 再算 $K$）以及**降模二成基的收尾方式**（[FullTarget.lean](../Lean/BKP/FullTarget.lean) 用普遍换系数 `change_coefficients`，纸面第 967 行用 $\det(K\bmod 2)=1$）：两者代数等价且纸面更紧凑，保持原貌即可。
  3. **[整同调无挠.md](../Lean/整同调无挠.md) 的免剖分整同调自由性证明**：纸面引用 Hatcher 作为标准背景输入完全合规，无需塞入第 6 节正文；仅需在文末或附录简述形式化如何免剖分实现该输入。

### （三）已独立核查严谨的环节
1. [整同调无挠.md](../Lean/整同调无挠.md) 与 [IntersectionFree.lean](../Lean/BKP/IntersectionFree.lean) 的两步消挠证明：横截轮廓闭分区 $K_i$ 在三块共点 $T$ 处的三象限局部结构使每条公共边分支至多含两个三块点，二稀疏对称取整 `d_n` 因其奇函数性质**即使在同一列出现两个同号 $+1$ 时仍成立**（故定理一 $2z=0$ 在不可定向甚至不连通曲面上如 $\mathbb{RP}^2$、Klein 瓶上亦真），再配合可定向双侧管带整泛函提升消二挠，逻辑完全闭合且无循环。
2. `EdgeGauge` $\to$ `EdgeFrame` $\to$ `EdgeTransverse` $\to$ `IntersectionSmoothContours` $\to$ `EdgeDual` $\to$ `IntersectionIntegralCore` $\to$ `EdgeLift` 的整厚核提升链路（含 $q=0$ 空矩阵退化分支）。
3. `CoareaPolarBlocks` $\to$ `CoareaPolarPaid` $\to$ `CoareaPolarCombined` $\to$ `IntegralScale` $\to$ `SurfaceFull` 的三块拼装、$k=0$ 空缝组退化分支 `normalized_empty`、预算上界 $128 b L_b^2$ 与面积还原链路。

### （四）本轮审阅范围之外的未读依赖声明
按只读指令限制，本报告未直接读取以下底层被导入文件（仅在本轮已读文件的接口层与两份中文说明文档层面核对了其类型签名与数学规约）：
1. 有向体积与局部交数底层：`SignedVolume`、`SignedEdge`（提供 `D.edge_regular` 与 `D.crosses_of_seam`）、`SignedCap`、`SignedCorridor`、`CapRead`；
2. 图删边与对偶转整基底层：`IntersectionThinGraph`（提供 `Q.drawing.prune` 与 `Drawing.integral_of_duals`）；
3. 横截轮廓二挠商群底层：`IntersectionTwoLevels` 及其下游 `IntersectionTwoLayers/Ends/Patches/Primitive/Factor`；
4. 层状投影几何底层：`CoareaPolarActual/Rows/Choices/Select/Separate/Sides/Nest/ModRow/Orient/Corner/Zero/Holes/Residue/Integer/Difference` 及推论 2 所在的 `SurfacePair`。
