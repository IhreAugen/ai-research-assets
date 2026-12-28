# 用 Lean 核对长度乘积证明

这里逐段核对[九页英文稿](../bkp.pdf)。**项目能编译，目前只证明了原稿的部分步骤。** 判断一个结论是否已经形式化，要读清声明的输入，再看结论里是否还出现原始曲面、闭测地线与同调基。

## 第一次读 Lean

在装有 Lean 4 扩展的 VS Code 里用「打开文件夹」打开包含 `lakefile.toml` 的这一层。打开 [BKP/Start.lean](BKP/Start.lean)，把光标放在 `by` 后面，再移到 `omega` 的下一行。Lean Infoview 显示证明进展。若看不到，可从命令面板搜索 `Lean 4: Toggle Infoview`。

已知条件出现在 ⊢ 的上方，⊢ 后面是还需证明的命题。`theorem` 引出命题，`by` 后面写如何证明。比如 `remaining_count` 从 $q+l+2k=b$ 推出 $2l+q\le 2b$。要验证 $q+l+2k=b$ 来自对曲面切开封帽的拓扑计算，还需要另外的证明。

## 与原稿的对应

| 原稿 | 源码和已证结论 | 仍从上游输入的内容 |
| --- | --- | --- |
| §1，§5 | [Constants.lean](BKP/Constants.lean) 中的 `log_conversion`、`harmonic_le_L` | 正秩、端点个数与秩的关系 |
| §4 式 (8)，§5 式 (9)、(11) | 同文件的 `cap_area`、`cap_weight`、`graph_budget` | 封帽面积、投影积分及树的估计 |
| §5 式 (13)、(14) | [Assembly.lean](BKP/Assembly.lean) 中的 `connector_tolerance`、`pay_connectors`、`preserve_product`、`pair_sum_bound` | 实际连接弧和边界分支与图上的对应，以及图消去界 |
| §5 末段 | `assembly_normalized`、`restore_area` 处理四块实数列、归一化和缩放 | 这些数列由曲面上的同调基给出，且基可逐条缩短为测地线 |

原稿中的任意小正误差在代码里有一个具体上限。连接弧的容差用 $16bL_b^2/(1+\sum_i c_i)$，厚核提升的总误差至多取 $bL_b$。主估计在误差前至多用掉 $62bL_b$，所以仍在 $64bL_b$ 内。允许 $q,l,k$ 中有空指标。

## 复算

本项目固定 Lean 和 Mathlib v4.37.1。首次从仓库下载时，在此文件夹运行以下命令。已有依赖时只需最后两行。

```text
lake exe cache get
lake build
lake env lean Check.lean
```

[Check.lean](Check.lean) 逐条打印已证结果使用的基础公理。当前核验的定理只用到 Lean 的标准公理 `propext`、`Classical.choice`、`Quot.sound` 的子集。没有在项目中增设曲面几何公理。检查公理只能说明证明所依赖的逻辑前提，不能替代检查定理陈述与原稿是否相同。

参考 [Lean 安装指南](https://lean-lang.org/install/manual/) 与 [Mathlib 项目说明](https://leanprover-community.github.io/install/project.html)。
