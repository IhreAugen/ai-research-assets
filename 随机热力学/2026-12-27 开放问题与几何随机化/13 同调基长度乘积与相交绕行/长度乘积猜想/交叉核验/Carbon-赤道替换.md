# 封帽路径有限接触与赤道短弧替换的独立反例审查

本次审查对照 [bkp-expanded.tex](../bkp-expanded.tex)（Lemma 12、Lemma 14 及 §5.4 Lemma 17）与 [IntersectionContactsBase.lean](../Lean/BKP/IntersectionContactsBase.lean)、[IntersectionContactsSegment.lean](../Lean/BKP/IntersectionContactsSegment.lean)、[IntersectionContacts.lean](../Lean/BKP/IntersectionContacts.lean)、[CoareaPolarStretch.lean](../Lean/BKP/CoareaPolarStretch.lean)、[CoareaPolarShortArc.lean](../Lean/BKP/CoareaPolarShortArc.lean)、[TreeCaps.lean](../Lean/BKP/TreeCaps.lean)、[CapRoutes.lean](../Lean/BKP/CapRoutes.lean)、[CapBase.lean](../Lean/BKP/CapBase.lean)。

---

## 一、极端退化情形的反例检验（已证机制核查）

在已实现的八个模块内，针对路径振荡、相切、过极点、对跖与系数环的攻击均被严密封堵：

1. **无穷次振荡、贴赤道正测集与端点退化（替代原稿 Lemma 12）**：原稿 `lem:trans` 依赖双侧管状领口与 Sard 定理平移法向坐标，要求障碍曲线双侧且路径端点避开障碍。新实现 `Contact.approximate` 改为局部冻结度量后的**单折点双线段替换**（`patch_piece`）：一旦细分小段落在局部拉直凸球 $C.e''W$（其中障碍 $F$ 为横轴 $\{u_2=0\}$）内，直接丢弃原弧内部（无论其含 $t^2\sin(1/t)$ 型无穷次穿插、沿赤道停留于正测 Cantor 集，还是分点重合的零长退化段），在起点 $a$ 的极小邻域内取严格偏离横轴的折点 $w$（$w_2 \ne 0$），连接 $a \to w \to b$。由 `line_finite`，只要线段一端 $w_2 \ne 0$，它与 $\{u_2=0\}$ 至多交于一点（每小段至多 $2$ 个接触参数）。**原端点 $a,b$ 即使本身就在赤道上亦保持不动**，无需双侧性、Sard 定理或曲面连通性；同时由凸球可缩性（`chart_edge`）在**任意交换环 $R$**（同时覆盖 $\mathbb F_2$ 与 $\mathbb Z$，且不要求可定向）上保持模三角边界的奇异一链类 `edge R`，乘法误差 $r^2$ 在全局拼合后由 `Piece.finish` 统一压入加法误差 $\varepsilon$。
2. **相切回弹与重入初始/终止帽**：`TreeCaps.split_bound` 与 `CapRoutes.Rims.split_route` 不判断横穿符号，直接在有限集 `{t | q t ∈ B.rings}` 的全部内点处切开。极小开子区间 $(a,b)$ 不碰赤道，由连通性二分（`Caps.classify`）必整体落在闭底面 `B.base` 或单一闭帽 `closure (B.cap c)` 内：若在赤道相切回弹至底面则原样保留；若回弹自同一闭帽返回同一赤道点，则替换段满足 `shortArc = 0`。极点间的路径即便中途反复重入起点帽、终点帽或单侧缝帽（`code : Fin (2k) ↪ C` 允许 $C$ 包含无极点配对的 $l$ 个单侧帽），中间段的两个切点均在 `B.rings ⊆ B.base` 上（`Gate` 赋端点费 $0$），故**半周代价 `half i`、`half j` 仅在 $t=0$ 与 $t=1$ 各计一次**；若两端为同一极点且全程未碰赤道（$i=j$），`local_route` 输出 `matchPt i` 处的常值路径，费用为 $0$。
3. **恰过极点与赤道对跖点**：`CoareaPolarShortArc.Lower.short_arc_closure` 未采用在极点奇异的球面经度角，而是在光滑笛卡尔圆盘坐标 `closedDisk 1` 上以**赤道起点** `pol 1 u` 为基点测量大圆球心角 `gauge x = R * theta (pol 1 u) (C.e.symm x)`。由球面三角不等式与 $g \ge g_0$（`Lower C R`），`gauge` 在包含极点 $(0,0)$ 与对跖点的整个闭帽上局部 $1$-Lipschitz（`Stretch ... 1`），经一维 Hausdorff 测度下界 `endpoint_le` 对任意自交或过极点的连续路径给出 `shortArc (2πR) u v ≤ q.length`。当赤道两端对跖（$|u-v|=1/2$）时，`shortArc = πR` 与过极点子午线长精确相等；`Rims.arc` 任选两条半赤道之一，因整个闭帽可缩（`Rims.null`），`Rims.same R c` 对任一选择均给出相同的相对一链类 `edge R`，且跨越参数相位接缝 $0 \sim 1$ 时 `shortArc l 0 v = shortArc l 1 v` 恒相容。

---

## 二、实质接口错位与最小具体反例

审查发现 **`TreeCaps.paid_from_caps` 的中间度量空间 `Y` 与 `CapRoutes` / `CapBase` 之间存在一处必须对准的度量接口陷阱**：

1. **反例 1（不能取 $Y = M$、`lift = S.project` 代入 `TreeCaps`）**：对双侧缝 $\alpha_j$，正负帽赤道上的匹配点 $z_+ = \mathrm{matchPt}(p_j)$ 与 $z_- = \mathrm{matchPt}(n_j)$ 粘回原曲面 $M$ 后重合为同一点（`anchor (p j) = anchor (n j)`）。于是任何映射 `push : M → M` 均无法把两点推到缝两侧的 `safe = M \ A` 中并以长度 $\le \eta$ 的短横弧单次穿缝；这也是 `CapRoutes` 改用路径全变差 `B.cost q = eVariationOn (B.lift ∘ q) univ` 而非端点距离 `edist_M` 的根本原因。
2. **反例 2（亦不能取 $Y = \text{↥}S.\mathrm{bottom}$ 配封帽面光滑度量 $g$ 的子空间距离或内在距离）**：原稿式 `(10)` 仅保证 $g_0 \le g \le \frac{21}{20}g_0$，而 `paid_from_caps` 中要求 `B.circ (B.code (p j)) = l j` 为原曲面度量 $g_0$ 下的缝周长。令光滑度量 $g$ 在底面 $S.\mathrm{bottom}$（含赤道）上恒等于 $\frac{21}{20}g_0$（而在帽深处平滑过渡至 $g_0$）：
   - 对赤道上邻近两点 $x,y$，其在 $g$ 下的距离为 $\sqrt{21/20}\,\mathrm{shortArc}(l_j,u,v) > \mathrm{shortArc}(l_j,u,v)$，**直接违反 `Caps.equator`**；
   - 同时两点经帽内部 $g_0$ 区的距离小于沿 $S.\mathrm{bottom}$ 内部（受 $\sqrt{21/20}$ 膨胀）的任何路径长，**违反子空间度量的 `Intrinsic Y`**。
3. **最小修正建议**：不必在带边流形 $S.\mathrm{bottom}$ 上另行构造 $g_0$-内在路径度量空间 `MetricSpace Y` 与 `Intrinsic Y`；直接令 `TreeCaps.connector` 调用 `CapRoutes.Rims.route`（取 `B : Caps T C M`，`lift = S.project`）在 `S.\mathrm{bottom}` 内生成的实际路径 `q : Path (matchPt i) (matchPt j)`（已满足 `B.cost q ≤ half i + p.length + half j`），再复合向内领圈推移 $P_u : S.\mathrm{bottom} \to \mathrm{Seam.space}\,A$。注意 $P_u$ 虽对 $d_M \circ S.\mathrm{project}$ **非全局 Lipschitz**（异侧赤道点 $d_M$-距离为 $0$ 而推开后距离为 $2u$），但将全变差分割加细到单张局部领圈叶（单侧缝上取弧长 $< \ell(\zeta_j)/2$ 的局部单射片）后，局部 $(1+\eta)$ 点对界对任意加细分割求和即严格给出 $(P_u \circ q).\mathrm{length}_M \le (1+\eta)\,B.\mathrm{cost}\,q$。

---

## 三、通向原稿 Lemma 14 与 §5.4 尚需补充的三项几何输入

除上述接口衔接外，以下三项桥梁尚未包含在本次八个文件内：

1. **闭路基点位于开帽内时的移基点步骤（Lemma 14 / `CappedCore.Lifts` 必需）**：`Contact.approximate_loop` 固定原基点 $x$，而 `CapRoutes.Rims.replace` 要求端点 `x ∈ B.base`。若输入闭路 $p : \mathrm{Path}\,x\,x$ 的基点 $x \in B.\mathrm{cap}\,c$，须补一步：利用假设 `loopClass R p ≠ 0` 与 `Rims.vanish R c` 反证逼近闭路 $q$ 不可能全留在闭帽 $\overline{B.\mathrm{cap}\,c}$ 内，取出某时刻 $t_0$ 使 $q(t_0) \in B.\mathrm{base}$，再沿圆周平移参数起点（由 `Singular.free_homotopy` 保任意环 $R$ 上的 `loopClass`、保弧长且保 `FiniteHits`），方可接入 `Rims.replace`。
2. **`CapBase` 到 `Caps`、`Straight` 与 `Rims` 的具体实例化**：需将 `S.hat`、`S.bottom`、`S.project` 填入结构，验证 $2k+l$ 条不交闭赤道满足 `Straight B.rings`（经 `Straight.iUnion`），由 $g \ge g_0$ 给出帽上 `Polar.Lower` 与底面上 `Caps.outside`，并给出跨 $0 \sim 1$ 接缝的赤道短弧路径 `Rims.arc` 及圆盘线性收缩 `Rims.null`。
3. **向内领圈推移 $P_u : S.\mathrm{bottom} \to \mathrm{Seam.space}\,A$**：既需提供 `S.put ∘ P_u` 在 `S.Capped` 内到包含映射的同伦（完成 `CappedCore.Lifts` 在 $\mathbb F_2$ 与 $\mathbb Z$ 上的同调等式），又需提供局部 $(1+\eta)$ 变差膨胀控制与穿缝法向短段 `cross j`（完成 §5.4 交数与长度预算）。
