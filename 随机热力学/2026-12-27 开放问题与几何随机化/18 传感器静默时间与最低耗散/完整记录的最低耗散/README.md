# 可逆二值传感器记录的最低熵产生

两篇理论稿研究同一类信号。观察者只能看到正、负两个符号及翻转时刻。即使正反播放完全等价，一次翻转后极短时间内再次翻转的概率过低仍会排除细致平衡。两篇稿件都要求隐藏模型精确重现所有时间窗内的联合概率，允许任意有限态连续时间马尔可夫链，不限制微观速率。微观态在时间反演下保持不变。

| 研究问题 | 正文 | 中文推导 | 复验 |
| --- | --- | --- | --- |
| 固定驱动下，多少个状态足以降低代价？ | [PDF](finite/finite.pdf) · [REVTeX](finite/finite.tex) | [推导](finite/derivation_zh.md) | [脚本](finite/verify.py) · [结果](finite/checks.json) |
| 弱驱动下，不限状态数最多能节省多少？ | [PDF](weak/weak.pdf) · [REVTeX](weak/weak.tex) | [推导](weak/derivation_zh.md) | [脚本](weak/verify.py) · [结果](weak/checks.json) |

## 结论及边界

时间单位取平均可见翻转率的倒数。用 $d^2$ 表示短时返回缺失量，$1+g$ 表示两条无翻转指数衰减率的平均值。$V_N$ 是允许至多 $N$ 个微观态的熵产生率下确界。$U=2d[\operatorname{artanh}d+\operatorname{artanh}(d/g)]$ 是四速率参考模型的成本。

- **固定驱动。** $V_4=V_5=U$ 且 $V_6=V_7$。六态成本严格低于 $U$ 的区间恰为 $g<g_{\mathrm s}(d)$，其中 $g_{\mathrm s}(d)=2+51d^2/40+O(d^4)$。在分界以上，对具有相应二维闭合性质的任意大网络仍成立 $\sigma\ge U$。两种时间方向都含额外模式的八态及更大网络仍是开放问题。
- **衰减率合并。** 固定 $d$ 令 $g\downarrow d$，任何固定状态数的代价均发散。允许增加状态时，维持足够大而固定的成本上限所需的状态数为 $\Theta(\log^*(1/(g-d)))$。上下界的首项常数分别为 2 与 4。
- **弱驱动。** 固定 $g$ 令 $d\downarrow0$，所有预算共享相同的二阶成本。无限制的四阶节省系数为 $(1+1/g)^2[3-\sqrt{1+4g}]_+^2/(24g)$。当 $0<g<2$ 时，每增加一对状态都严格改善最优四阶系数。最优投影坐标趋向缩放后的贝塔分布。$g=2$ 时四阶增益为零，固定驱动的六态结论仍允许更高阶节省。

[Dobrynin 与 Stroujkova](https://arxiv.org/abs/2611.24898) 给出四速率族内的最优值。[Park](https://doi.org/10.5281/zenodo.25221744) 已证明一段参数区间内五态等于四态、六态可严格降低成本。两篇稿件均标明相关先行结果。英文稿为待复核研究稿，未填写作者、单位与资助信息。

## 复现

推荐使用 Python 3.11 或更新版本。两个脚本都只用 CPU，复算数据后写入各自目录的 `checks.json`。去掉 `--plot` 可跳过绘图。脚本里的解析检查使用 Python 断言，请保留断言。

```shell
python -m pip install sympy numpy scipy mpmath matplotlib
python finite/verify.py --plot
python weak/verify.py --plot
```

固定驱动脚本使用有理数生成元和有理对数界，逐项验证平稳性、矩阵闭合、临界曲线展开及八次多项式的系数符号。弱驱动脚本使用 80 位十进制精度构造实例，核对生成元、成本、离散误差与噪声泊松传感器的极限公式。分位网格图直接取正则化参数为零，解析证明先固定正值再取极限。数值例子只用于复查相应步骤。

各子目录都含独立的 `references.bib` 及两幅 PDF 矢量图。安装 Tectonic 后，在对应目录执行 `tectonic finite.tex` 或 `tectonic weak.tex`。也可使用包含 REVTeX 4.2、BibTeX 的常规 TeX 发行版。两份稿件可分别编译。
