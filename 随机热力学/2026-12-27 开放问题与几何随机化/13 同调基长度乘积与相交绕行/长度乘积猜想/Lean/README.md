# 用 Lean 核对长度乘积证明

这里逐段核对[英文展开稿](../bkp-expanded.pdf)。**项目能编译，目前只证明了原稿的部分步骤。** 判断一个结论是否已经形式化，要读清声明的输入，再看结论里是否还出现原始曲面、闭测地线与同调基。

## 第一次读 Lean

在装有 Lean 4 扩展的 VS Code 里用「打开文件夹」打开包含 `lakefile.toml` 的这一层。打开 [BKP/Start.lean](BKP/Start.lean)，把光标放在 `by` 后面，再移到 `omega` 的下一行。Lean Infoview 显示证明进展。若看不到，可从命令面板搜索 `Lean 4: Toggle Infoview`。

已知条件出现在 ⊢ 的上方，⊢ 后面是还需证明的命题。`theorem` 引出命题，`by` 后面写如何证明。比如 `remaining_count` 从 $q+l+2k=b$ 推出 $2l+q\le 2b$。要验证 $q+l+2k=b$ 来自对曲面切开封帽的拓扑计算，还需要另外的证明。

## 对照展开稿查证明

按[展开稿](../bkp-expanded.pdf)的引理编号列出。原九页稿和早期 Lean 注释中的公式编号沿用[短稿](../bkp.pdf)。各行的「已证明」均指左侧写明的推理和下列前提。计数与公理审计不判断输入条件是否已在每个黎曼曲面上成立。

| 位置 | Lean 已证明 | 仍需给出的输入或衔接 |
| --- | --- | --- |
| 定理 1，第 1 页 | [Target](BKP/Target.lean) 定义曲面的模二主目标 `SurfaceClaim`，[Constants](BKP/Constants.lean) 与 `claim_implies_bkp` 给出最终对数常数换算 | 没有得到无条件的 `SurfaceClaim` 证明 |
| 归一化，第 15、23 页 | [Area](BKP/Area.lean) 和 [AreaPositive](BKP/AreaPositive.lean) 从光滑度量推出面积有限、非空开集面积正。通过缩放张量、距离、路径、面积和测地线，`surfaceClaim_iff_normalized` 把原目标等价化到面积为 $b$ | 以直径平方为规范的二维 Hausdorff 测度乘 $\pi/4$ 定义面积。与坐标中的黎曼面积元相等仍待形式化 |
| 引理 3，第 3–4 页 | [Graph](BKP/Graph.lean) 从任意有限多重图给出带费用估计和有向整数圈基。[GraphPath](BKP/GraphPath.lean) 实现路径拼接及模二基 | 应用时须构造实际的图和费用 |
| 引理 4、5，第 4–10 页 | [Tree](BKP/Tree.lean) 实现共同扰动、Fubini 选取、排列平均、细化、距离控制和周长预算 | 距离函数的光滑逼近、单函数共面积、临界值零测、移动正则弧的局部表达。构造的边界仍需辨认为可剖分的曲面边界 |
| 引理 6、7，第 10–11 页 | [Singular](BKP/Singular.lean) 定义奇异同调。[Intrinsic](BKP/Intrinsic.lean)、[Local](BKP/Local.lean)、[Represent](BKP/Represent.lean)、[Geodesic](BKP/Geodesic.lean) 和 [Surface](BKP/Surface.lean) 从曲面假设得到闭路代表、极小化、模二最短基的存在。[Pair](BKP/Pair.lean) 给出两点距离等于短弧长 | 闭测地线按恒速局部极小闭路定义，含参数接缝。与光滑测地线方程的等价需另证 |
| 引理 8、9，第 11–13 页 | [Ball](BKP/Ball.lean) 从切片推导 $2R^2$ 再得 `core_from_slices`。[Net](BKP/Net.lean)、[Packing](BKP/Packing.lean) 和 [Skeleton](BKP/Skeleton.lean) 完成短路替换、打包、选边、实际闭路基及总长度估计 | 单位同调长度条件。从平滑距离函数生成 `Slices`，包括共面积、横截交点奇偶性和规则水平圈 |
| 引理 10–14、命题 15，第 13–18 页 | [Constants](BKP/Constants.lean) 处理已知帽面积以后的预算。封帽与接弧的一部分已在下行实现 | 从曲面构造最大独立短缝组、切开、封帽、度量平滑、秩关系、消除短圈和带交数的厚核提升，是主要缺口 |
| 引理 16、17，第 18–20 页 | [TreeBoundary](BKP/TreeBoundary.lean) 用三角片内边消去和极点小圈的局部同伦识别整组边界同调类。[TreeProjection](BKP/TreeProjection.lean) 给出投影长度上界，允许投影有重叠 | 实际穿孔区域的剖分、局部投影伸缩常数、极点小圈的绕数和源边界参数 |
| 引理 18，第 20–21 页 | [TreeGraph](BKP/TreeGraph.lean) 加弦并给出有序遍历。[TreeGluing](BKP/TreeGluing.lean)、[TreeCaps](BKP/TreeCaps.lean)、[TreeRelative](BKP/TreeRelative.lean) 给出实际穿缝闭路、模二配对、带符号弦系数和费用界 | 半球与赤道距离、可选有限接触的近似路径、领圈同时内推、避缝和正常穿缝的局部交数 |
| 引理 19、式 (20)，第 21–23 页 | [TreeSelection](BKP/TreeSelection.lean) 的 `normalized_from_local` 构造实际四块基，选出分支并缩短。[Assembly](BKP/Assembly.lean) 完成乘积和具体容差 | 需提供上列几何数据及厚核、单侧缝和双侧缝的交数。该定理有这些输入，不能直接用于任意光滑曲面 |
| 引理 20–22，第 23–27 页 | [Lattice](BKP/Lattice.lean) 与 [LatticeGraph](BKP/LatticeGraph.lean) 证明层状全幺模、行列式三反例、整格组合和选行结论 | 还需由嵌入图得到短整数核，在曲面上产生分离圈的有符号坐标，给出真正的整数交数形式 |
| 引理 23、推论 2，第 27–28 页 | [Pair](BKP/Pair.lean) 的 `pair_of_short_basis` 从短基推出单交结论。[PairMetric](BKP/PairMetric.lean) 的 `surface_pair_of_claim` 接到原主命题并给出切向量线性无关及局部方向 | 需要模二主界、曲面交数形式、秩为 $2g$，以及对角附近的距离平方有二阶连续导数或测地线方程。局部符号与整数交数仍需衔接 |

### 先看这三个声明

1. `surface_shortest_product` 直接从曲面条件得到一组使总乘积最小的模二基。这个结论不含常数 64。
2. `Ball.core_from_slices` 需要正秩、单位同调长度条件和可用的正则切片。给出这些输入后，它会自己选取最短基并构造短图。
3. `Tree.Paired.Boundary.normalized_from_local` 的输出已含常数 64、同一组闭测地线和模二基。阅读时可先展开 `Projected`、`Sources`、`Caps` 与 `CoreFacts`。关键问题是如何从原始曲面构造同一批满足它们的对象。

[展开稿](../bkp-expanded.pdf)给每条穿缝圈的容差是 $16bL_b^2/(1+\sum_i c_i)$。厚核总提升误差取 $bL_b$。连同误差总计不超过 $63bL_b$，因此所需的 $64bL_b$ 仍有余量。

## 复算

本项目固定 Lean 和 Mathlib v4.37.1。首次从仓库下载时，在此文件夹运行以下命令。已有依赖时只需最后两行。

```text
lake exe cache get
lake build
lake env lean Check.lean
```

[Check.lean](Check.lean) 列出主要定理的公理，随后遍历已导入的每个 BKP 模块，遇到额外公理就返回错误。编译器生成的辅助声明也会计数。当前核验的定理只用到 Lean 的标准公理 `propext`、`Classical.choice`、`Quot.sound` 的子集。没有在项目中增设曲面几何公理。检查公理只能说明证明所依赖的逻辑前提，不能替代检查定理陈述与原稿是否相同。

参考 [Lean 安装指南](https://lean-lang.org/install/manual/) 与 [Mathlib 项目说明](https://leanprover-community.github.io/install/project.html)。
