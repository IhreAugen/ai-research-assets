# 由单交测地线得到代数交强度的最优增长阶

[原稿推论 2](../长度乘积猜想/bkp-expanded.pdf#page=2) · [下界的 Lean 证明](KVolLower.lean#L69) · [文献核对](文献核对.md)

2026 年 12 月 28 日。[早期合稿](../length_product.tex#L84-L94)已给出这一增长阶。这里从 44 页展开稿的单交推论读出显式常数，单独核验下界，并用现有文献给出反向估计。原稿及本补充均待外部数学审阅。

## 问题

给定定向闭连通曲面 $S$ 上的光滑黎曼度量 $h$，记面积为 $A_h$。定义

$$
\mathrm{KVol}(S,h)=
 A_h \sup_{\alpha,\beta}
 \frac{|[\alpha]\cdot[\beta]|}{\ell_h(\alpha)\ell_h(\beta)}.
$$

上确界取遍正长度的分段光滑有向闭曲线对，分子为整数代数交数的绝对值。反转一条曲线可以调整符号。度量按比例缩放时面积和两条长度的乘积同倍变化。该量衡量给定相对长度的两条曲线能实现多大的代数交数。

[Boulanger 的 Remark 1.0.1](https://arxiv.org/pdf/2310.00130#page=3) 问，能否取与曲面无关的正数 $c$，证明 $\mathrm{KVol}\ge c\,g/\log^2(g+1)$。他在[研究计划第 7–8 页](https://julien-boulanger.github.io/webpage/assets/Research_Statement_en.pdf#page=7)中也分别提出非正曲率与无曲率限制的增长阶问题。下文所有对数均为自然对数。

## 下界

**命题。** 若亏格 $g\ge1$，则

$$
\mathrm{KVol}(S,h)
\ \ge\ \frac{g}{131^2\log^2(2g)}
\ \ge\ \frac{1}{262^2}\frac{g}{\log^2(g+1)}.
$$

**证明。** [原稿推论 2](../长度乘积猜想/bkp-expanded.pdf#page=2) 给出两条简单闭测地线 $\gamma,\delta$，唯一交点横截，方向可取成 $[\gamma]\cdot[\delta]=1$，且

$$
0<\ell_h(\gamma)\ell_h(\delta)\le
 (131\log(2g))^2 A_h/g.
$$

把这一对直接代入上确界，取倒数并约去面积即得第一项。再由 $2g\le(g+1)^2$ 得第二项。证毕。

这一步只要求存在一对达到上述下界的曲线。它没有断言该对曲线取得整个上确界。反过来，单由上确界很大，也不能直接保证交数恰为一。

## 同阶上界与下确界

令 $m_g$ 为亏格 $g$ 上所有光滑黎曼度量的 $\mathrm{KVol}$ 下确界，$m_g^{\le 0}$ 和 $m_g^{\mathrm{hyp}}$ 分别限制为非正曲率和曲率恒为 $-1$。当 $g\ge2$ 时，

$$
\frac{g}{131^2\log^2(2g)}
\ \le\ m_g\ \le\ m_g^{\le 0}\ \le\ m_g^{\mathrm{hyp}}
\ \le\ C\,\frac{g}{\log^2(2g)}.
$$

最后一项可从下列已有结果直接推出。

1. [Katz–Sabourau，定理 1.1](https://arxiv.org/pdf/2407.02041#page=2) 对每个充分大的亏格构造一张双曲曲面，其最短不可缩闭曲线的长度至少为 $c_0\log g$，这里 $c_0>0$ 与亏格无关。因此最短非分离闭测地线的长度 $\ell_1$ 也至少为 $c_0\log g$。
2. [Massart–Muetzel，定理 1.5](https://arxiv.org/pdf/1302.4692#page=3) 给出稳定范数下交形式的算子范数 $K\le 9/\ell_1^2$。任一闭曲线代表的同调类的稳定范数不超过曲线长度，因此 $\mathrm{KVol}\le A_h K$。代入双曲面积 $4\pi(g-1)$ 即得上界，有限个较小亏格可并入常数。另见 [Jiang–Pan，定理 1.3](https://arxiv.org/pdf/2404.15921#page=2) 给出的双曲空间双侧估计。

所以 $m_g$ 与 $m_g^{\le0}$ 都满足 $\asymp g/\log^2 g$。这里确定的是随亏格增长的阶。[Massart–Muetzel 的问题 1.3](https://arxiv.org/pdf/1302.4692#page=3) 所问的逐亏格最佳常数、是否取得、极值度量的刻画均未由此解决。带一个锥点的平移曲面上精确下确界等于 $g$ 的猜想也不在本结论内。

## 证明核验的范围

[形式化文件](KVolLower.lean) 在几何亏格下调用 [geometric_pair](../长度乘积猜想/Lean/BKP/GeometricConjecture.lean#L178)。它显式构造交数为一的见证，证明对简单闭测地线对取上确界时的两个下界。使用扩展非负实数避免在上确界处预设有界。由于简单闭测地线属于分段光滑闭曲线，这个下界也适用于本文的定义。曲线类的包含关系、上界所引用的外部定理及其渐近合并在此用数学文字给出。

从已构建的 [Lean 工程](../长度乘积猜想/Lean/README.md) 目录执行以下命令。

```text
lake env lean ../../KVol/KVolLower.lean
```

用提交 8d99744 的工作目录和从其审阅包独立构建的副本各检查一次，退出码均为零，输出相同。两条公开定理只依赖 Lean 的 propext、Classical.choice 和 Quot.sound。
