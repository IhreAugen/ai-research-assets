# 19　间歇耗散下的最优决策时间

同一平均熵率的系统，为什么判断时间方向所需的时长可以相差任意多？这个课题把问题写成一个允许任意停时的序贯检验，在一族光滑非平衡稳态扩散上求出可达的最优物理时间，以及置信度变化时的首达分布。

建议先读[中文说明](19%20识别时间方向需要等多久.md)，再读 [4 页英文主稿](decision.pdf)和 [15 页独立补充证明](decision_proofs.pdf)。主稿按 REVTeX 的 PRL 版式排版，属于研究草稿，未投稿。证明和实验可以单独复核。

## 结果边界

- 对一个给定的有限三维环面扩散，在两个方向的错误率都保持 20% 时，两个正阈值的确定性策略把平均物理时间从 0.43158916 降到 0.40147439。有限例子严格比较两个策略，尚未求出这一组固定参数下所有规则的精确最优值。
- 单慢区集中极限下，对全部顺序规则求最优，固定错误率为 $\varepsilon$ 时，平均实验室用时主阶可节省 $2\varepsilon$ 的比例。此结论适用于多次判断的平均错误率。每条录像都必须达到同一后验置信度时，先碰到那个阈值才可作答。
- 多慢区时，最优时间由慢区等待尺度分布的低端分位积分控制。初始状态可见，抽样时所用的慢区标签可以完全隐去。有限探测带宽和开始下一次实验的额外成本未纳入模型。
- 关于现有工作的定位和文献链接，见中文说明第 11 节及补充证明第 9 节。没有查到给出本文全部公式和条件的先例。这一轮检索不能保证绝对优先权。正式投稿前应重点请序贯检验和扩散势理论方向的研究者复核补充证明中的引理 1、定理 2 与定理 4。

## 文件

| 文件 | 内容 |
|---|---|
| [decision.tex](decision.tex) 和 [decision_refs.bib](decision_refs.bib) | 英文主稿和 BibTeX 文献 |
| [decision_proofs.tex](decision_proofs.tex) | 独立证明、文献比较及数值方法 |
| [decision_checks.py](decision_checks.py) | 有限 Fourier 和、区间运算、独立后向边值求解 |
| [decisions.pdf](decisions.pdf) | 第一张图，有限反例和极限首达分布 |
| [decisions.csv](decisions.csv) 和 [first_exit.csv](first_exit.csv) | 第一张图的 491 个误判率和 361 个时间点，空单元格表示固定两阈值的混合比例无法实现该错误率 |
| [finite_checks.txt](finite_checks.txt) | 35 位与 70 位区间计算和 7 组独立差分结果 |
| [sphere_check.py](sphere_check.py) | 光滑球面模型的预解式检验 |
| [sphere_check.pdf](sphere_check.pdf) 和 [sphere_check.csv](sphere_check.csv) | 36 个原扩散首达变换与极限的比较，每组有 3 个网格 |
| [sphere_notes.txt](sphere_notes.txt) | 变换乘积近似误差界、网格诊断及其解释范围 |

## 复现

材料在本地 data_science 环境用单线程 CPU 计算，没有随机数、外部数据或网络输入。已验证的版本为 Python 3.13.5、NumPy 2.1.3、SciPy 1.15.3、Matplotlib 3.10.0、mpmath 1.3.0 和 Tectonic 0.17.0。数学计算不依赖特定硬件。首次运行 TeX 时若本地缺少宏包，Tectonic 可能需要下载宏包。

在副本中运行以下命令即可重新生成图表和论文。

```text
python decision_checks.py
python sphere_check.py
tectonic decision.tex
tectonic decision_proofs.tex
```

已从仅含两个 Python 脚本、两个 TeX 文件和一个 BibTeX 文件的独立目录重新运行。7 个图表、数据及数值日志逐字节一致。两篇 PDF 的字体均已嵌入，链接和内部引用已经检查。当前 Tectonic 在这台机器上会打印系统字体配置提示，REVTeX 的参考文献样式会报告 jnrlst 排序选项自动调整。输出中没有缺失文献、缺失字形或越界公式。
