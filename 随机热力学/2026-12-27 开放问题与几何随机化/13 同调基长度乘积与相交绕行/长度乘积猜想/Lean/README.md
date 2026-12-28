# 用 Lean 核对长度乘积证明

[全稿核验与逐条链接](全稿核验.md) · [英文展开稿](../bkp-expanded.pdf) · [原猜想逐项核对](原猜想逐项核对.md) · [数学定义对照](模二证明核对.md)

定理 1 和推论 2 已有 Lean 证明。对闭连通光滑黎曼曲面，模二基长度的几何平均至多为 $64\log_2(2b)\sqrt{A/b}$。可定向时可让同一批曲线兼作整数基。保留原文 $\ln b$ 的精确范围是 $b\ge 2$。秩一的字面反例由[实射影平面](BKP/ExampleProjective.lean)给出。正亏格时另可取两条横截恰交一次、整数交数为 $+1$ 的简单闭测地线。

**最快的核对路线**　先打开 [PeriodLength.lean](BKP/PeriodLength.lean)。第 118 行定义光滑周期测地线，第 158 行陈述基与乘积，第 184 行陈述相交两圈。没有预设距离。面积由坐标中的 Gram 行列式积分恢复，长度直接用 Mathlib 的速度积分。分割取上确界的长度和这个积分在任意子区间相等。

[Verify.lean](Verify.lean) 只导入 `BKP.PeriodLength`，独立展开结论的量词，在最后一个例子中把速度积分写到不等式左端。[GeometricConjecture.lean](BKP/GeometricConjecture.lean) 和 [Original.lean](BKP/Original.lean) 列出其他等价或较强的读法。检查源码是否与数学问题一致，建议同时看[单交与附录](核对-单交与附录.md)。

## 先从原曲面读到数学库

- [Statement.product](BKP/Statement.lean) 从拓扑曲面、光滑图册和黎曼张量出发，明确同一批闭路的正且有限的长度、光滑周期延拓、跨接缝局部极小性、两种基和两种长度界。
- [Statement.pair](BKP/Statement.lean) 把唯一交点、线性无关的两根单位切向量、整数交数 $+1$ 和两个长度界放在同一对曲线上。给出的定向任意，必要时交换两条曲线的次序。
- [CanonicalSurface](BKP/CanonicalSurface.lean) 从张量定义路径距离并证明拓扑不变。[Density](BKP/Density.lean) 和 [DensityUnity](BKP/DensityUnity.lean) 分别给出坐标积分的分块与单位分解公式。[SimplexFunctor](BKP/SimplexFunctor.lean) 把一维路径模型自然地同构到 Mathlib 的奇异同调函子，另证每条闭路的类在比较中保持。
- [Examples.lean](Examples.lean) 无前提地把两个统一陈述应用于平坦环面。以两个绕数求出模二与整数秩都为二，按基本方块积分得面积一。

## 第一次读 Lean

在装有 Lean 4 扩展的 VS Code 里用「打开文件夹」打开包含 `lakefile.toml` 的这一层。打开 [BKP/Start.lean](BKP/Start.lean)，把光标放在 `by` 后面，再移到 `omega` 的下一行。Lean Infoview 显示证明进展。若看不到，可从命令面板搜索 `Lean 4: Toggle Infoview`。

已知条件出现在 ⊢ 的上方，⊢ 后面是还需证明的命题。`theorem` 引出命题，`by` 后面写如何证明。比如 `remaining_count` 从 $q+l+2k=b$ 推出 $2l+q\le 2b$。这个关系本身由 [CapApplied](BKP/CapApplied.lean) 的 `reduced_rank` 证明。

## 对照展开稿查证明

逐段核对表按原稿版本保留相应位置及改写建议。重排后以引理标签为准。早期三个分表是[图与树](核对-图与树.md)、[封帽与厚部](核对-封帽与厚部.md)和[基的组装](核对-基的组装.md)。另外，[PaperOnce](BKP/PaperOnce.lean) 对逐坐标严格递增代价的极小基证明任意相交两圈恰交一次，给出乘积与总长两种版本。[PaperAppendix](BKP/PaperAppendix.lean) 单独证明一次二分即可消去挠元，并把唯一交点的奇偶性与符号联系起来。

按[展开稿](../bkp-expanded.pdf)的引理编号列出。原九页稿和早期 Lean 注释中的公式编号沿用[短稿](../bkp.pdf)。各局部引理可以带额外条件。看这些条件如何全部从原曲面得到，见 [SurfaceBasis](BKP/SurfaceBasis.lean) 的 `normalized_mod_two` 和 `assemble_surface`。

| 位置 | Lean 中的步骤 | 条件和衔接 |
| --- | --- | --- |
| 定理 1，第 1 页 | [Target](BKP/Target.lean) 和 [FullTarget](BKP/FullTarget.lean) 给出命题。[SurfaceBasis](BKP/SurfaceBasis.lean) 和 [SurfaceProduct](BKP/SurfaceProduct.lean) 证明模二部分 | [SurfaceFull](BKP/SurfaceFull.lean) 证明 `surface_integer` 和 `surface_full`。[SurfaceBounds](BKP/SurfaceBounds.lean) 证明同一族满足整数基、模二基和乘积界 |
| 归一化，第 17、25 页 | [Area](BKP/Area.lean) 和 [AreaPositive](BKP/AreaPositive.lean) 从光滑度量推出面积有限、非空开集面积正。通过缩放张量、距离、路径、面积和测地线，`surfaceClaim_iff_normalized` 把原目标等价化到面积为 $b$ | 以直径平方为规范的二维 Hausdorff 测度乘 $\pi/4$ 定义面积。[CoareaFreezing](BKP/CoareaFreezing.lean) 和 [CoareaSmooth](BKP/CoareaSmooth.lean) 已从光滑曲面的黎曼度量推出相应的局部比较 |
| 引理 3，第 3–4 页 | [Graph](BKP/Graph.lean) 从任意有限多重图给出带费用估计和有向整数圈基。[GraphPath](BKP/GraphPath.lean) 实现路径拼接及模二基 | 应用时须构造实际的图和费用 |
| 引理 4、5，第 5–10 页 | [Tree](BKP/Tree.lean) 实现共同扰动、Fubini 选取、排列平均、细化、距离控制和周长预算。[Coarea](BKP/Coarea.lean) 和 [CoareaUses](BKP/CoareaUses.lean) 导出全局带权共面积公式并接入分区树。[SardTree](BKP/SardTree.lean) 和 [SmoothCoarea](BKP/SmoothCoarea.lean) 从曲面条件给出面积与梯度表达、临界值零测、全尺度两两横截、避极点和无三重交。[CoareaApprox](BKP/CoareaApprox.lean) 已给出光滑距离近似。[SmoothGeometry](BKP/SmoothGeometry.lean) 中 `Coarea.tree_of_weight` 已从原来的权条件推出带权分区估计 | [CoareaMotionGeometry](BKP/CoareaMotionGeometry.lean) 的 `weighted_tree` 又给出各片的半平面或象限模型、边界的有限分段光滑结构和简单可求长圈分解。[附录 B](../bkp-expanded.pdf#page=31) 和下列引理 17 说明怎样直接从带角边界得到所需同调关系 |
| 引理 6、7，第 11–12 页 | [Singular](BKP/Singular.lean) 定义奇异同调。[Intrinsic](BKP/Intrinsic.lean)、[Local](BKP/Local.lean)、[Represent](BKP/Represent.lean)、[Geodesic](BKP/Geodesic.lean) 和 [Surface](BKP/Surface.lean) 从曲面假设得到闭路代表、极小化、模二最短基的存在。[Pair](BKP/Pair.lean) 给出两点距离等于短弧长 | 闭测地线按恒速局部极小闭路定义，含参数接缝。[IntersectionOrient](BKP/IntersectionOrient.lean) 已给出周期延拓的光滑性和浸入条件，显式联络方程仍需另译 |
| 引理 8、9，第 13–15 页 | [Ball](BKP/Ball.lean) 从切片推导 $2R^2$ 再得 `core_from_slices`。[Net](BKP/Net.lean)、[Packing](BKP/Packing.lean) 和 [Skeleton](BKP/Skeleton.lean) 完成短路替换、打包、选边、实际闭路基及总长度估计。[CoareaBall](BKP/CoareaBall.lean) 以简单水平圈的长度等于一维测度接入共面积公式。[Segments](BKP/Segments.lean) 用有限细分把短图做成嵌入图并保留同调像与长度上界 | [SurfaceThick](BKP/SurfaceThick.lean) 中 `surface_core` 与 `surface_short_graph` 只要求正秩和单位同调长度条件。如何在封帽曲面上得到后一条件见下文 |
| 引理 10、11，第 15–17 页 | [Segments](BKP/Segments.lean) 细分距离极小段，允许共线重叠，给出开集内同调相等的简单多边形分解。[Rounding](BKP/Rounding.lean) 的 `surface_simple_loops` 在同一开集里给出光滑单圈，核验周期接缝、正则速度、嵌入与总长度误差 | [Calibration](BKP/Calibration.lean) 的 `diagonal_smooth` 已从光滑黎曼度量给出所需的对角正则性 |
| 引理 12–14、命题 15，第 17–20 页 | [Seams](BKP/Seams.lean) 在实际曲面上选出最大独立短缝组。[CappedCore](BKP/CappedCore.lean) 从共同内点的交数与闭路提升推出封帽面没有非零同调短圈，给出提升基、总长度和非奇异交数矩阵。[Constants](BKP/Constants.lean) 核对帽面积预算 | 已有不相交管带、[开补集连通性](BKP/ActualSeam.lean)和给定共同内点交数与满射时的[秩公式](BKP/SeamRank.lean)。[光滑封帽面](BKP/TubeAtlas.lean) 和[开嵌入下的交数相容](BKP/CapCommon.lean)已构造。[TubeMetric](BKP/TubeMetric.lean) 和 [TubeCaps](BKP/TubeCaps.lean) 在同一比较度量上实现半球控制。[CapApplied](BKP/CapApplied.lean) 完成内推、提升、秩和厚核预算 |
| 引理 16、17，第 21–22 页 | [TreeBoundary](BKP/TreeBoundary.lean) 用三角片内边消去和极点小圈的局部同伦识别整组边界同调类。[TreeProjection](BKP/TreeProjection.lean) 给出投影长度上界，允许投影有重叠 | [CoareaBoundaryZero](BKP/CoareaBoundaryZero.lean) 和 [CoareaBoundaryTree](BKP/CoareaBoundaryTree.lean) 已经用逐块切除法消去源区域的剖分条件。[CoareaPolarTree](BKP/CoareaPolarTree.lean) 将实际投影、带权长度控制和绕极点参考圆接入同一棵树 |
| 引理 18，第 23–24 页 | [TreeGraph](BKP/TreeGraph.lean) 加弦并给出有序遍历。[TreeGluing](BKP/TreeGluing.lean)、[TreeCaps](BKP/TreeCaps.lean)、[TreeRelative](BKP/TreeRelative.lean) 给出实际穿缝闭路、模二配对、带符号弦系数和费用界 | [CapConnect](BKP/CapConnect.lean) 将两个不同的极点连回各自锚点。[CapCrossings](BKP/CapCrossings.lean) 在未粘合底面上内推并逐条计算短弧穿缝的读数 |
| 引理 19、式 (20)，第 24–25 页 | [CapRead](BKP/CapRead.lean) 与 [CapSelect](BKP/CapSelect.lean) 从穿缝读数构造四块基，选出实际分支并缩短。[Assembly](BKP/Assembly.lean) 给出乘积和容差 | [SurfaceBasis](BKP/SurfaceBasis.lean) 在有双侧缝时使用 `normalized_from_reads`，无双侧缝时使用 `normalized_without_pairs`。旧的 [TreeSelection](BKP/TreeSelection.lean) 另给出带额外推移条件的版本 |
| 引理 20–22，第 26–30 页 | [EdgeDual](BKP/EdgeDual.lean) 从图上指定符号构造单交的零圆。[EdgeLift](BKP/EdgeLift.lean) 给出整基。[CoareaPolarCombined](BKP/CoareaPolarCombined.lean) 将层状极点集合给出的整系数读数接到实际选圈与预算 | [附录 C](../bkp-expanded.pdf#page=33) 及[整同调无挠](整同调无挠.md)处理背景格。[有向交数](有向交数.md)与[层状投影](层状投影.md)说明整符号和行列式 |
| 引理 23、推论 2，第 30–33 页 | [Pair](BKP/Pair.lean) 的 `pair_of_short_basis` 从短基推出单交结论。[PairMetric](BKP/PairMetric.lean) 的 `surface_pair_of_claim` 接到原主命题并给出切向量线性无关及局部方向。[IntersectionFlat](BKP/IntersectionFlat.lean) 和 [IntersectionPair](BKP/IntersectionPair.lean) 从局部直线图计算穿越奇偶性，并在一组有检测圈的代表上构造非退化模二双线性形式。[IntersectionExchange](BKP/IntersectionExchange.lean) 通过局部跳变与交换论证去掉了原先的移动条件 | [IntersectionContours](BKP/IntersectionContours.lean) 已给出真实曲面上的交形式，无需 `GeometricResolution`。[SurfacePair](BKP/SurfacePair.lean) 使用实际的 `orientedPairing` 与 `diagonal_C2`，仅用 $b=2g$ 记亏格，得到简单闭测地线的唯一横截交点、模二交数一和局部符号。无需全局整数交形式 |

### 先看这四个声明

1. [bkp_product](BKP/SurfaceProduct.lean) 逐字写出 $b\ge 2$ 的乘积界。把光标放到 `B` 的类型上可查看奇异同调模的基。
2. [normalized_mod_two](BKP/SurfaceBasis.lean) 只有选短缝、构造管带和在同一封帽面上组装三步。沿 `assemble_surface` 阅读会看到正文四块对象的来源。
3. [bkp_pair](BKP/SurfacePair.lean) 给出自然对数版本的单交点对。打开 [HasOrientedPair](BKP/PairMetric.lean) 可以看到唯一交点和两条单位切向量线性无关的条件。
4. [surface_full](BKP/SurfaceFull.lean) 将两个系数版本合并。由 [FullTarget](BKP/FullTarget.lean) 的 `common_basis_iff` 核对同一批路径的换系数。另见 [product_integral](BKP/SurfaceBounds.lean)。

[展开稿](../bkp-expanded.pdf)给每条穿缝圈的容差是 $16bL_b^2/(1+\sum_i c_i)$。厚核总提升误差取 $bL_b$。连同误差总计不超过 $63bL_b$，因此所需的 $64bL_b$ 仍有余量。

## 怎样从曲面得到引理 8 和引理 9

[RegularBall.lean](BKP/RegularBall.lean) 的 `core_from_levels` 给出正文引理 9 同一个系数 $32$。设基圈经过球心，它的每条短半弧都实现距离。沿着它走到对径点时，平滑距离近似 $f$ 从低于 $t$ 走到高于 $t$。

1. [CrossingSign](BKP/CrossingSign.lean) 对每个简单零点 $r$ 除掉 $s-r$，在该点以导数补值。每除一次，端点函数值的乘积变一次号。[SardLine](BKP/SardLine.lean) 由同维 Sard 引理得到沿圈几乎处处正则。[LevelHits](BKP/LevelHits.lean) 将参数展开到实轴上，再用半开区间和不相交分支重排交点。
2. [Intersection](BKP/Intersection.lean) 由基圈局部两侧得到模二泛函，允许两侧标记随图改变。在每个简单水平圈上，正则性迫使过基圈时切换局部侧。模二零类因此贡献偶数次。这里只需要测试这一条基圈，无须预设整张曲面的非退化相交形式。
3. [CoareaIso](BKP/CoareaIso.lean)、[CoareaNormalization](BKP/CoareaNormalization.lean) 证明平面等直径不等式和二维测度归一化。[CoareaSurface](BKP/CoareaSurface.lean) 给出 $\mu_{HE}^2=(\pi/4)\mu_H^2$。[CoareaDensity](BKP/CoareaDensity.lean)、[CoareaFrame](BKP/CoareaFrame.lean)、[CoareaCoordinates](BKP/CoareaCoordinates.lean) 从坐标下的局部点对距离比较同时推出面积密度和水平弧长密度，接到共面积公式。
4. [CoareaSmooth](BKP/CoareaSmooth.lean) 从正则点构造上述坐标。[SardPlane](BKP/SardPlane.lean) 直接证明平面到实线的临界值零测。两个临界点的梯度均为零，梯度的严格可微性给出两点间函数差的一致小量估计 $o(|x-y|^2)$。再用二维 Hausdorff 测度控制临界像。[SardSurface](BKP/SardSurface.lean) 在坐标中证明曲面上单函数、函数对和函数三元组的零测断言。
5. [CoareaApprox](BKP/CoareaApprox.lean) 同时控制距离逼近误差和梯度。[TraceSmooth](BKP/TraceSmooth.lean) 在对角正则性条件下证明沿测地线的导数存在，包含参数接缝。[IntersectionNormal](BKP/IntersectionNormal.lean) 用同一前提把单圈在局部拉成坐标轴。
6. [LineInterior](BKP/LineInterior.lean) 和 [LineCircle](BKP/LineCircle.lean) 从有限条嵌入弧的内部覆盖出发。固定起点后，在所有简单弧中选一条，令其经过的已标记端点集合极大。终点附近的空方向只能走回起点。[LevelArcs](BKP/LevelArcs.lean) 把这一结论应用于正则水平，用紧区间上的长度控制证明各圈可求长。分解允许空水平。
7. [SmoothGeometry](BKP/SmoothGeometry.lean) 的 `Ball.area_of_diagonal` 给出沿极小基圈的 $2R^2$ 面积界。`Ball.core_of_diagonal` 与 `Ball.embedded_of_diagonal` 分别给出总长度至多 $(32B+q)L_q$ 的闭路基和总长至多 $(32B+q)/2$ 的嵌入图。[SurfaceThick](BKP/SurfaceThick.lean) 将所需的对角正则性自动代入。这里 $B$ 是当前度量下的面积，$q$ 为正秩，非零模二同调闭路长度至少为一。

### 按原度量表述的厚情形

设 $b>0$。如果每条非零模二类闭路长度至少为 $\sqrt{A/b}$，则 [厚曲面定理](BKP/SurfaceThick.lean) `thick_surface` 给出闭测地线基，其长度几何平均不超过

$$
33\log_2(2b)\sqrt{A/b}.
$$

缩放前后的测度、同调类与长度都在证明中核对。[ShortSimple](BKP/ShortSimple.lean) 进一步证明，只需对光滑简单闭路检查这个下界。若存在更短的非零连续闭路，先选小于长度差的正容差，在原曲面内作有限光滑单圈分解。至少一个分量同调非零，长度又小于总预算，矛盾。归一化之后若最大短缝组为空，`thick_of_empty_maximal` 直接给出同一结论。

**为什么距离平方在对角附近光滑。** 在局部坐标中先把速度作为未知函数。[Velocity](BKP/Velocity.lean) 和 [Endpoint](BKP/Endpoint.lean) 在连续速度的 Banach 空间中求解积分形式的 Euler–Lagrange 方程，得到随两端点光滑变化的曲线。[Energy](BKP/Energy.lean) 证明恒速和能量的一阶变分。[MetricField](BKP/MetricField.lean) 把这些事实用于坐标中的度量。记这条曲线的能量为 $W(x,y)$，末速度为 $v(1)$。于是

$$
D_y W(x,y)[u]=2g_y(v(1),u),\qquad g_y(v(1),v(1))=W(x,y).
$$

故每个 $\delta>0$ 下，$\sqrt{W+\delta}$ 对第二个变量的梯度范数至多为一。沿足够短的竞争路径积分，并让 $\delta$ 下降到零，得到 $\sqrt W\le d$。取端点在更小的球中，就能保证所有接近下确界的短路径都留在坐标图内。反向不等式由构造出的恒速路径直接给出。[Calibration](BKP/Calibration.lean) 以此证明 $W=d^2$，全程无需先假设极小曲线族光滑。

### 一条路径怎样从帽子回到原曲面

[TubeCapped](BKP/TubeCapped.lean) 以开补集和每个边界分支的一张闭圆盘为底集。外壳用弧长坐标接回原曲面的领圈。[TubeClosed](BKP/TubeClosed.lean) 证明紧致、Hausdorff 与道路连通性。[TubeAtlas](BKP/TubeAtlas.lean) 给出光滑结构。单侧缝的法向绕一圈反号，所以一个边界分支要走两圈，周长已在 [TubeRate](BKP/TubeRate.lean) 中翻倍。

1. [IntersectionContacts](BKP/IntersectionContacts.lean) 在赤道拉直的坐标盘内放一个离轴折点。两条线段至多给出两次接触。避开所有赤道的部分可以保持原状。新旧一链模边界相等，端点不动。
2. [CapContract](BKP/CapContract.lean) 把整个闭帽连续收缩到一点。[CapArc](BKP/CapArc.lean) 在实轴上选取周期参数的最短增量，算出短弧回投后的长度。[CoareaPolarShortArc](BKP/CoareaPolarShortArc.lean) 证明若度量逐向量支配半球度量，留在闭帽的连续路径长度至少是两端间的赤道短弧长。
3. [CapRoutes](BKP/CapRoutes.lean) 逐个接触时刻切开，合成一条实际路径。若两端均在闭底面上，它与原路径在封帽面上模边界相等。若从极点出发，首次抵达赤道后补到指定点，增加至多半周长。后一段只需控制长度。
4. [CapLift](BKP/CapLift.lean) 的 `Rims.lifts` 将这些步骤与领圈推移组合。对同调非零的闭路，先循环换基点到闭底面，再作近似。系数可以是任意交换环。
5. [CapInward](BKP/CapInward.lean) 和 [CapStretch](BKP/CapStretch.lean) 把点向闭底面内部推移任意小的量并控制总变差。对于粘回后重合的一对锚点，这一步保留各自的侧别。[CapApplied](BKP/CapApplied.lean) 的 `lift_all` 把它用于闭路，在封帽面上保持原类。

### 有短缝时，怎样排除封帽面上的短圈

令 $U$ 为从原曲面 $M$ 删去最大短缝组后留下的开集，$i:U\to M$ 是包含映射。[Induced](BKP/Induced.lean) 直接在奇异链上给出诱导同态。对 $U$ 内任何长度小于一的闭路，先在 $U$ 内分解成光滑单圈。每一个分量都与缝组不交，所以由最大性，其在 $M$ 中的类在缝的张成空间里。这是 `short_in_complement`。

[CappedCore](BKP/CappedCore.lean) 以 $j:U\to Y$ 表示把共同内点看成封帽面上的点。证明分成两项。

1. `Lifts` 表示 $Y$ 上每条有限长非零同调闭路都能从 $U$ 内的闭路得到相同的类，后者按原度量只多任意小的长度。
2. `Common` 表示内点中的两个类在 $M,Y$ 上交数相同，缝与内点类交数为零，且 $Y$ 上交数非退化。[CapCommon](BKP/CapCommon.lean) 已从开嵌入推出这一项。

第一项推出 $j_*$ 满射。若 $Y$ 有短的非零类，就能从 $U$ 中长度仍小于一的圈提升。它在 $M$ 里是缝的线性组合，因而在 $Y$ 里与 $j_*$ 的整个像正交。第二项迫使它为零。这样得到 `Common.unit`。再由引理 9 得到短基，平分总容差后逐条提升，得到 `Common.core`。秩为零时直接取空族。提升基的交数矩阵等于 $Y$ 上原基的交数矩阵，故仍非奇异。

### 连通性与秩各用到什么

[附录 A](../bkp-expanded.pdf#page=29) 与 [Germ](BKP/Germ.lean)、[JumpRank](BKP/JumpRank.lean)、[Relative](BKP/Relative.lean) 使用同一个商空间。把在开补集 $U$ 内的所有一链都读作零。短坐标盘内的读数能写成端点差，两侧的差沿整条缝不变。单侧缝换号无碍，因为系数是模二。故在这个商中，所有闭链和端点在 $U$ 中的路径都只需每条缝的一个跳变量。

[IntersectionSection](BKP/IntersectionSection.lean) 将任意模二泛函做成符号转移函数。逐个加入光滑鼓包的平方，得到与测试闭路同时横截的正则零集。[IntersectionContours](BKP/IntersectionContours.lean) 由零圆实现给定泛函，得出 `surfaceForm_nondegenerate`。[IntersectionSeam](BKP/IntersectionSeam.lean) 的 `surfaceForm_seam` 证明光滑单圈的交数就是由其两侧算出的奇偶性。这里不再需要预设带检测圈的图分解。

令 $P$ 是缝所张成的子空间，$G$ 是 $H_1(U)$ 在原面中的像。[ActualSeam](BKP/ActualSeam.lean) 从独立性、非退化性和避缝交数为零推出

$$
G=P^\perp,\qquad \dim G+\#A=b.
$$

于是跳变量所张的空间已经由闭链填满。[SeamConnected](BKP/SeamConnected.lean) 对补集两点间的任意路径减去一个同读数的闭链，再对边界测试道路分量的指示函数。得到开补集道路连通。此处没有使用封帽曲面的任何性质。

[TubeWidth](BKP/TubeWidth.lean) 的 `band_exists` 给出实际嵌入圆的法向管带。[TubeFamily](BKP/TubeFamily.lean) 给出全族共用的正宽度。[TubeSides](BKP/TubeSides.lean) 在双侧取两条走一周的边界，在单侧取一条走两周的边界。[SeamSign](BKP/SeamSign.lean) 及 [ActualSeam](BKP/ActualSeam.lean) 将两类返回符号与自交数零或一对应。在可定向情形 `oriented_count` 给出单侧集合为空。

由共同内点的交数相容和封帽映射满射，$G$ 映到 $H_1(Y)$ 的核为 $G\cap P$，恰好是 $k$ 条双侧缝的张成空间。因此 $q=b-(k+l)-k$。[SeamRank](BKP/SeamRank.lean) 的 `Common.rank` 给出这个恒等式。在实际封帽面上，[CapApplied](BKP/CapApplied.lean) 的 `reduced_rank` 先取 `lift_all` 推出满射，再应用这个计算。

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

在 [CoreIntegral](BKP/CoreIntegral.lean) 的 `Drawing.prune` 中，若保留边在模二一链模去三角边界后仍有关系，就删去关系中的一条边。用同一关系改写经过这条边的圈，满射得以保留。此时尚未得到整数同构。

用 [EdgeGauge](BKP/EdgeGauge.lean) 的局部势和 [EdgeFrame](BKP/EdgeFrame.lean) 的截面把一条保留边的内点标出来。[EdgeTransverse](BKP/EdgeTransverse.lean) 只在图外扰动，[IntersectionSmoothContours](BKP/IntersectionSmoothContours.lean) 取穿过该点的零圆。这样横截一次的测试给出整数坐标。引理 3 的短圈和标记边给出的交矩阵是对角元为正负一的三角阵。取行列式即可同时证明整数成基和交形式幺模。这里不必预先提供面分解或补集连通的证明。

[CoareaPolarBlocks](BKP/CoareaPolarBlocks.lean) 先对厚核、缝和穿缝圈组成的三块计算行列式，随后再用整可逆矩阵替换中间一块。正文提前替换，两次操作的行列式绝对值相同。

## 复算

本项目固定 Lean 和 Mathlib v4.37.1。初次检出后从本目录运行。第二个检查器若未随平台发行，可先运行普通重放。

```text
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean Examples.lean
lake env lean Check.lean
lake env lean Audit.lean
lake env lean Paper.lean
python -B audit_paper.py
lake env leanchecker --fresh BKP.PeriodLength
lake env leanchecker-paranoid --fresh BKP
```

[Check.lean](Check.lean) 列出主要定理的公理，随后遍历已导入的每个 BKP 模块，遇到额外公理就返回错误。编译器生成的辅助声明也会计数。当前核验的定理只用到 Lean 的标准公理 `propext`、`Classical.choice`、`Quot.sound` 的子集。没有在项目中增设曲面几何公理。检查公理只能说明证明所依赖的逻辑前提，不能替代检查定理陈述与原稿是否相同。

[Audit.lean](Audit.lean) 另行核对实体文件、模块、定理的证明体、占位项、重名声明和到主定理的依赖。它拒绝项目公理。编译器为递归和归纳类型产生的三个执行辅助声明在这里单列，并检查项目的其余声明均不引用它们。另查 `fare` 与 `treeFare` 两个逻辑定义的安全属性。[Paper.lean](Paper.lean) 逐组打印 157 条定理及其类型，[audit_paper.py](audit_paper.py) 重读这些结果核对索引。最后两条命令从空环境重放指定模块及其导入，使用同一发行版的 Lean 内核。

参考 [Lean 安装指南](https://lean-lang.org/install/manual/) 与 [Mathlib 项目说明](https://leanprover-community.github.io/install/project.html)。
