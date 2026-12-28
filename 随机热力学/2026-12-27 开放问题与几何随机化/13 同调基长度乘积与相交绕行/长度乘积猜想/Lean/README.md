# 用 Lean 核对长度乘积证明

这里逐段核对[九页英文稿](../bkp.pdf)。**项目能编译，目前只证明了原稿的部分步骤。** 判断一个结论是否已经形式化，要读清声明的输入，再看结论里是否还出现原始曲面、闭测地线与同调基。

## 第一次读 Lean

在装有 Lean 4 扩展的 VS Code 里用「打开文件夹」打开包含 `lakefile.toml` 的这一层。打开 [BKP/Start.lean](BKP/Start.lean)，把光标放在 `by` 后面，再移到 `omega` 的下一行。Lean Infoview 显示证明进展。若看不到，可从命令面板搜索 `Lean 4: Toggle Infoview`。

已知条件出现在 ⊢ 的上方，⊢ 后面是还需证明的命题。`theorem` 引出命题，`by` 后面写如何证明。比如 `remaining_count` 从 $q+l+2k=b$ 推出 $2l+q\le 2b$。要验证 $q+l+2k=b$ 来自对曲面切开封帽的拓扑计算，还需要另外的证明。

## 与原稿的对应

| 原稿 | 源码和已证结论 | 仍从上游输入的内容 |
| --- | --- | --- |
| §1 | [Target.lean](BKP/Target.lean) 声明原曲面上的命题，证明 `claim_implies_bkp` | `SurfaceClaim` 本身待证。使用按直径平方定义的 Hausdorff 测度，归一化系数为 $\pi/4$ |
| §1，§4 | [Singular.lean](BKP/Singular.lean) 用奇异边和三角形构造 $H_1$，证明同伦不变、反向和拼接公式。[Intrinsic.lean](BKP/Intrinsic.lean) 证明路径长度可逼近黎曼距离 | 与曲面相交配对、切开封帽的关系 |
| §§1、4 | [Area.lean](BKP/Area.lean) 的 `finite_area` 从紧黎曼曲面假设推出二维 Hausdorff 测度有限。[Local.lean](BKP/Local.lean) 从紧坐标覆盖证明小球内闭路的类为零 | 面积与黎曼体积元的识别 |
| §§4、7 | [Represent.lean](BKP/Represent.lean) 给出模二或整数类的可求长代表、有限生成和两种极小基的存在性。[Geodesic.lean](BKP/Geodesic.lean) 实现同调类极小化。[Surface.lean](BKP/Surface.lean) 在曲面上实例化，并证明基圈可用闭测地线逐条代换 | 这些存在性和缩短结论不再要求额外几何引理，最短基的长度估计仍待证 |
| §§4、7 | [Pair.lean](BKP/Pair.lean) 的 `sum_basis_halves` 与 `product_basis_halves` 证明两点距离等于较短弧长。`pair_of_short_basis` 控制交点个数并从配对中取出一对 | 后一结论使用主界、无退化交替配对、相离代表的配对为零及相遇测地线的局部性质。横截在此按拐角可缩短来检验 |
| §2 | [Graph.lean](BKP/Graph.lean) 的 `weighted_cycle_basis` 处理任意有限多重图，含自环、重边与零权。[GraphPath.lean](BKP/GraphPath.lean) 把有向圈实现为连续路径，控制长度并给出模二基 | 应用时须给出图、边长费用和几何实现 |
| §3 | [Tree.lean](BKP/Tree.lean) 的 `tree_from_surface_data` 从距离近似、共面积和正则值数据构造分区树，证明距离与周长预算 | 光滑近似、单函数共面积、临界值零测、移动弧的局部积分表示 |
| §4 式 (6) 到 (5) | [Net.lean](BKP/Net.lean) 的短路替换、[Packing.lean](BKP/Packing.lean) 的打包及 [Skeleton.lean](BKP/Skeleton.lean) 的 `core_from_balls` 共给出一组实际闭路代表的同调基 | 在每个非零同调类的闭路长度至少为一的条件下，先给一组可求长的基，且在它的像上半径 $1/8$ 的球面积至少为 $1/32$ |
| §5 | [TreeGraph.lean](BKP/TreeGraph.lean) 由分区树实际加弦，得到秩、标记、弦的有序遍历，以及常数为 56、112 的两个估计 | 将极点间路径穿缝拼成曲面闭路，再识别相交数 |
| §5–6 | [Lattice.lean](BKP/Lattice.lean) 的层状集合全幺模性、四块基、行列式为三的反例。[LatticeGraph.lean](BKP/LatticeGraph.lean) 验证弦坐标、选行、配对与长度重排 | 几何曲线、交数矩阵及各曲线长度与图计价相符 |
| §1，§5 | [Constants.lean](BKP/Constants.lean) 中的 `log_conversion`、`harmonic_le_L` | 正秩、端点个数与秩的关系 |
| §4 式 (8)，§5 式 (9)、(11) | 同文件的 `cap_area`、`cap_weight`、`graph_budget` | 封帽面积、投影积分及树的估计 |
| §5 式 (13)、(14) | [Assembly.lean](BKP/Assembly.lean) 中的 `connector_tolerance`、`pay_connectors`、`preserve_product`、`pair_sum_bound` | 实际连接弧和边界分支与图上的对应，以及图消去界 |
| §5 末段 | `assembly_normalized`、`restore_area` 处理四块实数列、归一化和缩放 | 需由曲面构造给出这些数列及实际同调基。逐条缩短已证 |

原稿中的任意小正误差在代码里有一个具体上限。连接弧的容差用 $16bL_b^2/(1+\sum_i c_i)$，厚核提升的总误差至多取 $bL_b$。主估计在误差前至多用掉 $62bL_b$，所以仍在 $64bL_b$ 内。允许 $q,l,k$ 中有空指标。

## 复算

本项目固定 Lean 和 Mathlib v4.37.1。首次从仓库下载时，在此文件夹运行以下命令。已有依赖时只需最后两行。

```text
lake exe cache get
lake build
lake env lean Check.lean
```

[Check.lean](Check.lean) 列出主要定理的公理，随后遍历已导入的每个 BKP 模块，遇到额外公理就返回错误。编译器生成的辅助声明也会计数。当前核验的定理只用到 Lean 的标准公理 `propext`、`Classical.choice`、`Quot.sound` 的子集。没有在项目中增设曲面几何公理。检查公理只能说明证明所依赖的逻辑前提，不能替代检查定理陈述与原稿是否相同。

参考 [Lean 安装指南](https://lean-lang.org/install/manual/) 与 [Mathlib 项目说明](https://leanprover-community.github.io/install/project.html)。
