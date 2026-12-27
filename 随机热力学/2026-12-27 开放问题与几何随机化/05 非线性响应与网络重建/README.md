# 单一电流的混合响应与隐藏耗散

[中文研究札记](只测一条边的电流能恢复多少耗散.md) · [英文论文草稿](response.pdf) · [TeX 源文件](response.tex) · [参考文献](references.bib)

只看一条边的电流，能否从响应中恢复内部耗散？在本文采用的控制方式下，一阶静态响应允许任意大的耗散。在真实图无割点、存在非零驱动且仪表对至少一条环路有非零读数时，势垒和势阱的混合二阶响应在一般工作点决定全部跃迁率。只需知道状态标签、候选边以及控制对速率的精确倍率。有限幅度实验也能同时恢复哪些边实际存在。

**研究状态。** 本稿包含本次推导、独立复核的演算、程序与检索记录。它尚未经过同行评议。文件不涉及任何投稿或对外发送。

## 建议阅读顺序

1. 中文札记前两节用五态模型给出一个完整反例。整条可见录像和它的一阶动态反应都不变。对隐藏区施加共同控制后，两个平均电流足以恢复两条未知速率。
2. 英文稿第 IV、V 节证明一般的一阶歧义和混合二阶反演。附录 B、C 给出势垒工作点为什么一般不奇异，以及有限读数为什么足够。
3. 附录 D 至 H 处理控制幅度、单外场、割点、数值实验与舍入误差。已知控制方式是关键。完全被动地接收一段时间序列不满足本文的观测条件。

## 可复现结果

| 资料 | 内容 |
|---|---|
| [reproduce.py](reproduce.py) | 稳态前向计算、反演、计数实验、图集与出图 |
| [certify.py](certify.py) | 四态例的有理数反演区间检查 |
| [验证摘要](results/verification.txt) | 参数、版本、随机种子、误差与斜率 |
| [四态反演输入](results/four_state_input.csv) | 每行五个校准倍率和四个电流 |
| [舍入区间](results/certificates.csv) | 保留二至八位小数的确定性误差区间 |
| [一阶歧义](results/first_order_family.csv) | 平均流、方差率与一阶响应固定时的耗散变化 |
| [隐藏三环扫参](results/hidden_ring.csv) | 保持隐藏净流不变时的正反率反演 |
| [单窗口计数分布核查](results/count_law.csv) | 均值与归一化误差、Poisson 截断概率 |
| [有限计数统计](results/sampling.csv) | 两组参数、每档 4000 次重复，无效解计作失败 |
| [控制幅度和数值病态](results/conditioning.csv) | 混合控制与单一外场的局部误差放大 |
| [已知图的检验](results/graph_checks.csv) | 538 张双连通图各一组随机速率 |
| [未知图的检验](results/unknown_graph_checks.csv) | 把所有状态配对当成候选边后独立重测 |
| [五态图](results/hidden.pdf) 与 [四态图](results/resolution.pdf) | 论文使用的矢量图，另有供笔记显示的 PNG |

在本目录执行下列命令可用已有的 data_science 环境和 CPU 重跑。程序默认在当前资料目录的 results 内覆盖生成的同名结果。下面使用单独的复算目录，保留随稿数值。

~~~powershell
conda run -n data_science python reproduce.py --output rerun
conda run -n data_science python certify.py --folder rerun
~~~

运行仅需 Python、NumPy、SciPy、Matplotlib、NetworkX、mpmath，不请求网络服务。实际核查使用 Python 3.13.5 和单线程 BLAS。脚本内设置 CPU 线程限制。加上 --quick 可缩小计数重复数及图集检查规模，用于快速核对程序。脚本输出记录了完整版本号。

在源文件所在目录用 Tectonic 编译英文稿，或使用装有 REVTeX 4.2 的 LaTeX 和 BibTeX 发行版。需要保留 references.bib 与 results 中两张矢量图的相对路径。

~~~powershell
tectonic response.tex
~~~

## 本次结果与已有工作的关系

下列分界很重要。状态寿命的扰动公式、Poisson 修正、树公式、涨落响应关系和一般解析系统辨识原理都有既有文献。它们在本文中承担了不同的步骤。

| 已有工作 | 这里接着处理的问题 |
|---|---|
| [Owen 等，PRX 2020](https://doi.org/10.1103/PhysRevX.10.011066)，尤其式 (13) | 状态扰动给出占据变化。将它与另一个独立的势垒扰动结合，能否还原所有未知率 |
| [Aslyamov 与 Esposito，PRL 2024](https://doi.org/10.1103/PhysRevLett.133.107103)、[Ptaszyński 等，PRL 2024](https://doi.org/10.1103/PhysRevLett.133.227101)、[Aslyamov 等，PRL 2025](https://doi.org/10.1103/PhysRevLett.134.157101) | 已有静态响应、精度界和方差恒等式。本文构造保留同一阶响应而耗散无上界的连续族，并给出缺少的混合信息 |
| [Basu 等，2015](https://doi.org/10.1039/C4CP04977B)、[Bao 与 Liang，式 (2)、附录 B](https://arxiv.org/abs/2412.19602) | 二阶响应携带时间对称动力学信息，单参数有限扰动也能推断局部代谢成本变化。这里要反演的是整张网的速率 |
| [Harunari 等，PRL 2024，预印本第 4 页](https://arxiv.org/pdf/2402.13193#page=4)、[Bebon 与 Speck，PRL 2026](https://doi.org/10.1103/jcm3-57d8) | 单边扰动的仿射关系引出拓扑和速率反演。本文使用已知标签、可以逐一控制的候选边和势阱，给出充分实验及唯一性证明 |
| [van der Meer 等，PRX 2022](https://doi.org/10.1103/PhysRevX.12.031025)、[Raghu 与 Neri，2025](https://doi.org/10.1007/s10955-025-03433-w)、[Roman，2026 预印本](https://arxiv.org/abs/2609.12598) | 等待时间、有效亲和力、被动协方差能约束耗散。本文的干预信息与这些统计量不同 |
| [Sontag，J. Nonlinear Sci.](https://doi.org/10.1007/s00332-002-0506-0) | 一般解析观测可用有限组实验分辨。本稿先证明单外场的指数分离条件，再推导对窄场范围的病态指数 |

## 检索范围与待核查风险

2026 年 12 月 27 日检索了 arXiv 正文、期刊页面、作者存档和 Crossref 元数据。重点筛选有限状态跳跃链、稳态平均读数、局部势垒和势阱控制、隐藏耗散与反演唯一性。较近方向还核查了 [频域涨落响应](https://arxiv.org/abs/2605.05038)、[有限时间鞅表述](https://arxiv.org/abs/2611.26267)、[环通量的多线性](https://arxiv.org/abs/2612.06952) 和 [经典响应与互线性](https://arxiv.org/abs/2610.16894)。这些文章处理不同的正向关系或观测集。

实际检索词包括 “static response inverse dissipation entropy production exact estimate currents”, “nonlinear response kinetic entropy production barriers”, “second order response frenetic inference”, “mutual linearity inference rates”, “lumpability hidden dissipation kinetic perturbations”, “reconstruct transition rates stationary distributions Markov perturbations” 和 “identifiability metabolic reaction networks steady-state measurements”。本文的审阅范围不足以保证没有其他独立发现。

当前最重要的物理限制是精确知道干预如何改变跃迁率。实际装置若有成组耦合、未建模的平行通道，或不同构象的倍率校准偏差，给出的线性系数就可能出错。论文给的是理想模型下结构可识别性和可核查的读数误差分析。人工模拟使用独立制备的稳态时间窗，尚无真实单分子实验验证。
