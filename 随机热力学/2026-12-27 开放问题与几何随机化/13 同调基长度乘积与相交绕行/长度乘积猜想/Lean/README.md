# 用 Lean 核对长度乘积证明

这里逐段核对[英文展开稿](../bkp-expanded.pdf)。**项目能编译，目前只证明了原稿的部分步骤。** 判断一个结论是否已经形式化，要读清声明的输入，再看结论里是否还出现原始曲面、闭测地线与同调基。

## 第一次读 Lean

在装有 Lean 4 扩展的 VS Code 里用「打开文件夹」打开包含 `lakefile.toml` 的这一层。打开 [BKP/Start.lean](BKP/Start.lean)，把光标放在 `by` 后面，再移到 `omega` 的下一行。Lean Infoview 显示证明进展。若看不到，可从命令面板搜索 `Lean 4: Toggle Infoview`。

已知条件出现在 ⊢ 的上方，⊢ 后面是还需证明的命题。`theorem` 引出命题，`by` 后面写如何证明。比如 `remaining_count` 从 $q+l+2k=b$ 推出 $2l+q\le 2b$。要验证 $q+l+2k=b$ 来自对曲面切开封帽的拓扑计算，还需要另外的证明。

## 对照展开稿查证明

按[展开稿](../bkp-expanded.pdf)的引理编号列出。原九页稿和早期 Lean 注释中的公式编号沿用[短稿](../bkp.pdf)。各行的「已证明」均指左侧写明的推理和下列前提。计数与公理审计不判断输入条件是否已在每个黎曼曲面上成立。

| 位置 | Lean 已证明 | 仍需给出的输入或衔接 |
| --- | --- | --- |
| 定理 1，第 1 页 | [Target](BKP/Target.lean) 定义曲面的模二主目标 `SurfaceClaim`，[Constants](BKP/Constants.lean) 与 `claim_implies_bkp` 给出最终对数常数换算 | [FullTarget](BKP/FullTarget.lean) 给出完整目标及整基到模二基的换系数。两部分目标都还待证 |
| 归一化，第 16、24 页 | [Area](BKP/Area.lean) 和 [AreaPositive](BKP/AreaPositive.lean) 从光滑度量推出面积有限、非空开集面积正。通过缩放张量、距离、路径、面积和测地线，`surfaceClaim_iff_normalized` 把原目标等价化到面积为 $b$ | 以直径平方为规范的二维 Hausdorff 测度乘 $\pi/4$ 定义面积。[CoareaFreezing](BKP/CoareaFreezing.lean) 和 [CoareaSmooth](BKP/CoareaSmooth.lean) 已从光滑曲面的黎曼度量推出相应的局部比较 |
| 引理 3，第 3–4 页 | [Graph](BKP/Graph.lean) 从任意有限多重图给出带费用估计和有向整数圈基。[GraphPath](BKP/GraphPath.lean) 实现路径拼接及模二基 | 应用时须构造实际的图和费用 |
| 引理 4、5，第 4–10 页 | [Tree](BKP/Tree.lean) 实现共同扰动、Fubini 选取、排列平均、细化、距离控制和周长预算。[Coarea](BKP/Coarea.lean) 和 [CoareaUses](BKP/CoareaUses.lean) 导出全局带权共面积公式并接入分区树。[SardTree](BKP/SardTree.lean) 和 [SmoothCoarea](BKP/SmoothCoarea.lean) 从曲面条件给出面积与梯度表达、临界值零测、全尺度两两横截、避极点和无三重交。[CoareaApprox](BKP/CoareaApprox.lean) 已给出光滑距离近似。[SmoothGeometry](BKP/SmoothGeometry.lean) 中 `Coarea.tree_of_weight` 已从原来的权条件推出带权分区估计 | 还需区域的带角曲面结构、边界参数化与剖分 |
| 引理 6、7，第 10–11 页 | [Singular](BKP/Singular.lean) 定义奇异同调。[Intrinsic](BKP/Intrinsic.lean)、[Local](BKP/Local.lean)、[Represent](BKP/Represent.lean)、[Geodesic](BKP/Geodesic.lean) 和 [Surface](BKP/Surface.lean) 从曲面假设得到闭路代表、极小化、模二最短基的存在。[Pair](BKP/Pair.lean) 给出两点距离等于短弧长 | 闭测地线按恒速局部极小闭路定义，含参数接缝。与光滑测地线方程的等价需另证 |
| 引理 8、9，第 12–14 页 | [Ball](BKP/Ball.lean) 从切片推导 $2R^2$ 再得 `core_from_slices`。[Net](BKP/Net.lean)、[Packing](BKP/Packing.lean) 和 [Skeleton](BKP/Skeleton.lean) 完成短路替换、打包、选边、实际闭路基及总长度估计。[CoareaBall](BKP/CoareaBall.lean) 以简单水平圈的长度等于一维测度接入共面积公式。[Segments](BKP/Segments.lean) 在对角附近距离平方为 $C^2$ 的条件下，用有限细分把短图做成嵌入图并保留同调像与长度上界 | 单位同调长度条件，距离平方在对角附近为 $C^2$。下文给出 `Ball.core_of_diagonal` 及其同一组几何输入下的嵌入图 `Ball.embedded_of_diagonal` |
| 引理 10、11，第 14–15 页 | [Segments](BKP/Segments.lean) 细分距离极小段，允许共线重叠，给出开集内同调相等的简单多边形分解。[Rounding](BKP/Rounding.lean) 的 `surface_simple_loops` 在同一开集里给出光滑单圈，核验周期接缝、正则速度、嵌入与总长度误差 | 细分需要距离平方在对角附近为 $C^2$，单侧修补要求它在对角附近光滑 |
| 引理 12–14、命题 15，第 15–18 页 | [Constants](BKP/Constants.lean) 处理已知帽面积以后的预算。接弧的一部分已在下行实现 | 从曲面构造最大独立短缝组、保证有限横截、切开、封帽、度量平滑、秩关系、消除短圈和带交数的厚核提升，是主要缺口 |
| 引理 16、17，第 19–20 页 | [TreeBoundary](BKP/TreeBoundary.lean) 用三角片内边消去和极点小圈的局部同伦识别整组边界同调类。[TreeProjection](BKP/TreeProjection.lean) 给出投影长度上界，允许投影有重叠 | 实际穿孔区域的剖分、局部投影伸缩常数、极点小圈的绕数和源边界参数 |
| 引理 18，第 21–22 页 | [TreeGraph](BKP/TreeGraph.lean) 加弦并给出有序遍历。[TreeGluing](BKP/TreeGluing.lean)、[TreeCaps](BKP/TreeCaps.lean)、[TreeRelative](BKP/TreeRelative.lean) 给出实际穿缝闭路、模二配对、带符号弦系数和费用界 | 半球与赤道距离、可选有限接触的近似路径、领圈同时内推、避缝和正常穿缝的局部交数 |
| 引理 19、式 (20)，第 22–24 页 | [TreeSelection](BKP/TreeSelection.lean) 的 `normalized_from_local` 构造实际四块基，选出分支并缩短。[Assembly](BKP/Assembly.lean) 完成乘积和具体容差 | 需提供上列几何数据及厚核、单侧缝和双侧缝的交数。该定理有这些输入，不能直接用于任意光滑曲面 |
| 引理 20–22，第 24–28 页 | [Lattice](BKP/Lattice.lean)、[LatticeGraph](BKP/LatticeGraph.lean) 与 [CoreIntegral](BKP/CoreIntegral.lean) 从图的面与局部交数条件得到整数厚核，证明层状全幺模、行列式三反例、整格组合和选行结论 | 还需构造补域和逐面零边界，核实局部穿越交数与整同调自由性，在曲面上产生分离圈的有符号坐标，给出真正的整数交数形式 |
| 引理 23、推论 2，第 28–29 页 | [Pair](BKP/Pair.lean) 的 `pair_of_short_basis` 从短基推出单交结论。[PairMetric](BKP/PairMetric.lean) 的 `surface_pair_of_claim` 接到原主命题并给出切向量线性无关及局部方向。[IntersectionFlat](BKP/IntersectionFlat.lean) 和 [IntersectionPair](BKP/IntersectionPair.lean) 从局部直线图计算穿越奇偶性，并在一组可移动、有检测圈的代表上构造非退化模二双线性形式 | 需要模二主界、给出这组代表及其移动、秩为 $2g$，以及对角附近的距离平方有二阶连续导数或测地线方程。局部符号与整数交数仍需衔接 |

### 先看这三个声明

1. `surface_shortest_product` 直接从曲面条件得到一组使总乘积最小的模二基。这个结论不含常数 64。
2. `Ball.core_from_slices` 需要正秩、单位同调长度条件和可用的正则切片。给出这些输入后，它会自己选取最短基并构造短图。
3. `Tree.Paired.Boundary.normalized_from_local` 的输出已含常数 64、同一组闭测地线和模二基。阅读时可先展开 `Projected`、`Sources`、`Caps` 与 `CoreFacts`。关键问题是如何从原始曲面构造同一批满足它们的对象。

[展开稿](../bkp-expanded.pdf)给每条穿缝圈的容差是 $16bL_b^2/(1+\sum_i c_i)$。厚核总提升误差取 $bL_b$。连同误差总计不超过 $63bL_b$，因此所需的 $64bL_b$ 仍有余量。

## 引理 8 的输入现在缩减到了什么

[RegularBall.lean](BKP/RegularBall.lean) 的 `core_from_levels` 给出正文引理 9 同一个系数 $32$。设基圈经过球心，它的每条短半弧都实现距离。沿着它走到对径点时，平滑距离近似 $f$ 从低于 $t$ 走到高于 $t$。

1. [CrossingSign](BKP/CrossingSign.lean) 对每个简单零点 $r$ 除掉 $s-r$，在该点以导数补值。每除一次，端点函数值的乘积变一次号。[SardLine](BKP/SardLine.lean) 由同维 Sard 引理得到沿圈几乎处处正则。[LevelHits](BKP/LevelHits.lean) 将参数展开到实轴上，再用半开区间和不相交分支重排交点。
2. [Intersection](BKP/Intersection.lean) 由基圈局部两侧得到模二泛函，允许两侧标记随图改变。在每个简单水平圈上，正则性迫使过基圈时切换局部侧。模二零类因此贡献偶数次。这里只需要测试这一条基圈，无须预设整张曲面的非退化相交形式。
3. [CoareaIso](BKP/CoareaIso.lean)、[CoareaNormalization](BKP/CoareaNormalization.lean) 证明平面等直径不等式和二维测度归一化。[CoareaSurface](BKP/CoareaSurface.lean) 给出 $\mu_{HE}^2=(\pi/4)\mu_H^2$。[CoareaDensity](BKP/CoareaDensity.lean)、[CoareaFrame](BKP/CoareaFrame.lean)、[CoareaCoordinates](BKP/CoareaCoordinates.lean) 从坐标下的局部点对距离比较同时推出面积密度和水平弧长密度，接到共面积公式。
4. [CoareaSmooth](BKP/CoareaSmooth.lean) 从正则点构造上述坐标。[SardPlane](BKP/SardPlane.lean) 直接证明平面到实线的临界值零测。两个临界点的梯度均为零，梯度的严格可微性给出两点间函数差的一致小量估计 $o(|x-y|^2)$。再用二维 Hausdorff 测度控制临界像。[SardSurface](BKP/SardSurface.lean) 在坐标中证明曲面上单函数、函数对和函数三元组的零测断言。
5. [CoareaApprox](BKP/CoareaApprox.lean) 同时控制距离逼近误差和梯度。[TraceSmooth](BKP/TraceSmooth.lean) 在对角正则性条件下证明沿测地线的导数存在，包含参数接缝。[IntersectionNormal](BKP/IntersectionNormal.lean) 用同一前提把单圈在局部拉成坐标轴。
6. [LineInterior](BKP/LineInterior.lean) 和 [LineCircle](BKP/LineCircle.lean) 从有限条嵌入弧的内部覆盖出发。固定起点后，在所有简单弧中选一条，令其经过的已标记端点集合极大。终点附近的空方向只能走回起点。[LevelArcs](BKP/LevelArcs.lean) 把这一结论应用于正则水平，用紧区间上的长度控制证明各圈可求长。分解允许空水平。
7. [SmoothGeometry](BKP/SmoothGeometry.lean) 的 `Ball.area_of_diagonal` 给出沿极小基圈的 $2R^2$ 面积界。`Ball.core_of_diagonal` 与 `Ball.embedded_of_diagonal` 分别给出总长度至多 $(32B+q)L_q$ 的闭路基和总长至多 $(32B+q)/2$ 的嵌入图。这些定理均须假设归一化同调收缩长度至少为一，以及距离平方在对角线附近为 $C^2$。

### 按原度量表述的厚情形

设 $b>0$。如果每条非零模二类闭路长度至少为 $\sqrt{A/b}$，仍假定距离平方在对角线附近为 $C^2$，则 `short_basis_thick` 给出闭测地线基，其长度几何平均不超过

$$
33\log_2(2b)\sqrt{A/b}.
$$

缩放前后的测度、同调类与长度都在证明中核对。要去掉对角正则性，先在连续速度空间中解局部端点问题。[Velocity](BKP/Velocity.lean) 和 [Endpoint](BKP/Endpoint.lean) 正在做这件事。当前证明在坐标度量光滑、中心非退化时积分形式的 Euler–Lagrange 方程有随端点光滑变化的局部解。还需把它的能量与曲面距离平方认同。

### 另一条从定量坐标图出发的特例

[Charts.lean](BKP/Charts.lean) 的 `short_basis_of_charts` 给出下面的特例。它用的是 [Target.lean](BKP/Target.lean) 中同一个面积、同调和闭测地线定义。

取 $b>0$，把原度量的距离乘以 $\sqrt{b/A}$。假定在缩放后的曲面上，每一点 $x$ 都有一个以它为原点的坐标图 $e$，满足以下两条。

1. 定义域包含 $B_x(1/2)$，值域是含欧氏圆盘 $B_0(1/8)$ 的凸开集。
2. $e$ 在 $B_x(1/8)$ 上、$e^{-1}$ 在 $B_0(1/8)$ 上各自是 $21/20$-Lipschitz。

长度小于一的闭路整个落在以它起点为中心的半径 $1/2$ 球里，故能在图中收缩。另一方面，坐标方块 $[-1/12,1/12]^2$ 中离原点最远的点距离为 $\sqrt{2}/12<5/42$。乘 $21/20$ 后小于 $1/8$，所以曲面小球的坐标像覆盖这个方块。把目标坐标换成最大范数，正向 Lipschitz 常数仍至多是 $21/20$。最大范数下按直径平方定义的二维 Hausdorff 测度在这个方块上的值恰是 $1/36$。因此

$$
A(B_x(1/8))\ge\frac{\pi}{4}\frac{1}{36}\left(\frac{20}{21}\right)^2>\frac1{53}.
$$

从这里开始用正文引理 9 的证明。打包至多给 $53b$ 个中心，图的短圈基总长至多 $(53b+b)L_b$。取同类极小闭路、用算术几何平均不等式，再恢复原度量，得到基的长度几何平均不超过 $54L_b\sqrt{A/b}$。

这个特例替换的是引理 8 的面积来源。归一化**固定尺度**上的两个坐标条件比逐点存在任意小的光滑图强。不能把它们当成一般光滑曲面的自动性质。正文的切片路线仍在 [Ball.lean](BKP/Ball.lean) 与 [Thick.lean](BKP/Thick.lean) 中保留。若有正文要求的单位同调长度与切片数据，`thick_from_slices` 在归一化面积下给出 $33L_b$。

**例子和适用范围。** 平坦方环面 $\mathbb R^2/(\sqrt2\mathbb Z)^2$ 面积和模二秩都等于 $2$。在任意点把一个半径介于 $1/2$ 与 $\sqrt2/2$ 之间的圆盘提升到平面。小球内任意两点的提升相距至多 $1/4$，短于最短非零平移的一半。两点间在环面和图上的距离相等，因此两个 Lipschitz 常数都可取 $1$。

相反，如果归一化后曲面含有一段周长为 $\delta$、长度超过 $1/4$ 的等距乘积圆柱，从中截面的一点出发，长度小于 $1/8$ 的路径到不了圆柱两端。这个球的面积至多为 $\delta/4$，当 $\delta<4/53$ 时会违反坐标条件推出的面积界。这两个例子只用来说明坐标条件，未在 Lean 中构造具体度量。

### 引理 20 中两种基的核对

[CoreIntegral.lean](BKP/CoreIntegral.lean) 和正文都先删去把不同补域隔开的边，用面边界保持模二满射。补集连通以后，每条保留边有横截一次的闭路。正文在生成森林之外的边上测试基本圈，得到单位矩阵。Lean 在引理 3 的标记边上测试同一个图的短圈基，得到对角元为 $1$ 或 $-1$ 的三角矩阵。左乘整数逆矩阵即得相同的左逆。两种基相差一个整可逆变换，最后实际计长度的都是引理 3 的短圈。尚须把可微曲面上的补域、面边界和横截交数构造出来。

## 复算

本项目固定 Lean 和 Mathlib v4.37.1。首次从仓库下载时，在此文件夹运行以下命令。已有依赖时只需最后两行。

```text
lake exe cache get
lake build
lake env lean Check.lean
```

[Check.lean](Check.lean) 列出主要定理的公理，随后遍历已导入的每个 BKP 模块，遇到额外公理就返回错误。编译器生成的辅助声明也会计数。当前核验的定理只用到 Lean 的标准公理 `propext`、`Classical.choice`、`Quot.sound` 的子集。没有在项目中增设曲面几何公理。检查公理只能说明证明所依赖的逻辑前提，不能替代检查定理陈述与原稿是否相同。

参考 [Lean 安装指南](https://lean-lang.org/install/manual/) 与 [Mathlib 项目说明](https://leanprover-community.github.io/install/project.html)。
