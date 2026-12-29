# 零输入事件的误差有多大？

一次也没进粒子，有两种可能。源头一直没尝试注入，或者每次尝试时入口都被占着。只测平均电流和噪声，能把这个罕见事件的指数衰减率算到哪一阶？

[英文主稿，4 页](zero.pdf) · [完整证明与核验，10 页](zero_proofs.pdf) · [选题核查](选题核查.md) · [前稿](../2026-12-29%20排斥电流与高阶涨落/README.md)

这是前稿第八节留下的端点问题。内部研究稿，供复核。所有结论先在固定网络上取长时间极限。

## 先看一个站点

源以速率 $a$ 尝试填满它，漏端以速率 $b$ 尝试排空它。若起初为空，零输入要求源始终不动作，概率是 $e^{-at}$。若起初已满，第一次成功输入要等一次排空再等一次填入。从稳态开始，零输入概率的指数衰减率是 $\min(a,b)$。当 $a=b$，指数前还有随时间增长的因子。这说明初态和“成功输入”的定义都重要。

## 任意网络的最优误差阶

每个站点最多有一个粒子。内部无向边以各自的速率交换占据，两个接触端分别把站点填满和排空。计数 $Q_t$ 只加成功注入。设 $G$ 是稳态平均输入率，$F$ 是长期方差率除以 $G$，记超额噪声 $\varepsilon=F-1/3$。令

$$
J=-\lim_{t\to\infty}\frac{\log\Pr(Q_t=0)}{Gt}.
$$

**主结论是线性阶。** 对每个有限加权网络，有与拓扑、尺寸和速率无关的常数 $C$，使

$$
\frac{\pi^4}{112}\varepsilon
\le \frac{\pi^2}{4}-J
\le C\varepsilon .
$$

前稿得到的上界是 $O(\varepsilon^{1/14})$。现在上下界同阶。这里控制的是衰减率。即使 $\varepsilon$ 很小，观察足够久以后，概率本身也能相差许多倍。

对整个低电流区间也有一致结论。记 $P(z)=\lim_{t\to\infty}\log\mathbb E[z^{Q_t}]/(Gt)$，$z=\cos^2\theta$，$0\le\theta\le\pi/2$。偏差 $D(z)=P(z)+\theta^2$ 介于 $\varepsilon\theta^4/7$ 和 $C\varepsilon\theta^4$ 之间。若用 $j$ 表示输入率除以 $G$，在 $0\le j\le1$ 上，扩散预测的速率函数比真实值高 $\Theta(\varepsilon(1-j)^2)$。

### 哪些网络还能算出首项？

令两端电压为 1 和 0，内部满足电流守恒。边 $e$ 的电压降为 $\delta_e$，速率为 $c_e$，记 $C_m=\sum_e c_e|\delta_e|^m$，包括接触边。则 $G=C_2$，$G\varepsilon=2C_4/3+2B$，其中 $B$ 从两个不能重合的随机游走者的吸收方程求出。

先把每条边能直接算的部分扣掉，记 $q_e=\theta\delta_e$ 和 $T=\sum_e c_e(q_e^2-\sin^2 q_e)$。剩余 $GD-T$ 始终非负。若每条边的 $|q_e|$ 都足够小，这部分与 $\theta^4 B+R$ 同阶。$R$ 是把 $\sin q_e\cos q_e$ 投影到两端取零的电势梯度上所得的加权平方范数，解一次线性方程即可。一般网络另有大电压边的余项，见[补充稿定理 1](zero_proofs.pdf#page=2)。

若 $B+C_6=o(C_4)$，则 $D(0)/\varepsilon\to\pi^4/32$。例如用 $L-1$ 个内部层连接两端，每层 $w$ 个站点，相邻层完全相连，层间总速率为 1。精确结果为

$$
\varepsilon=\frac{2}{3L^2}
+\frac{(L-1)(L-2)}{3L^2(Lw-1)} .
$$

当 $L$ 增长且 $w/L\to\infty$，上式第一项主导。普通链对应 $w=1$，此时 $\varepsilon=1/(3L)$，双粒子项主导。图中链的奇偶差异只记录有限尺寸数值。

![链长和层宽对端点误差的影响](width.png)

### 只看有限阶累积量能否确定首项？

**任意预先固定的阶数都不够。** 对每个 $k\ge2$，可以让两组网络的前 $k+1$ 阶长期累积量完全相同，同时让共同的 $\varepsilon\to0$，而两组的 $J$ 仍相差正比于 $\varepsilon$ 的量。即使要求内部连通，也能做到。具体构造和连通化证明见[补充稿第七节](zero_proofs.pdf#page=8)。

若不限制站点数，给出前 $k+1$ 阶**精确**累积量时，最优估计在所有网络上的最坏绝对误差为 $\Theta(1/k)$。上界用一个明确的多项式求出。下界取两套单站并联阵列，使 $k(J_+-J_-)\to 2\log(2)/\pi$。例如 $k=4$ 的两套阵列前五阶完全相同，归一化衰减率分别约为 1.8266 与 1.7185。再并入同一条长链，按电导占比缩小阵列权重，即得到上面的低噪声反例。

![相同累积量下两组阵列的衰减率和加入长链后的差异](ambiguity.png)

### 证明中解决了什么困难？

零输入处，计数矩阵按粒子数分块后恰好给出两端自旋相反的交换模型。前稿用到的角度系数在这里会发散。新证明在基态上做弱的局部加权。加权参数由一个变分问题确定，二阶变分同时控制三个自旋方向的相关矩阵。非负振幅允许把局部平均方向限制在同一个半圆里。这样一阶项可以写成沿边的角度差，利用电流守恒消去。最后将加权变换还原，核对它引入的能量误差。反向估计使用双粒子方程构造带相关的试探态。两边均不要求随网络尺寸一致的谱隙。

## 复现

在本目录用 Python 3.12.16、[锁定的依赖](requirements.txt) 和 Tectonic 0.17.0 复现。以下为 PowerShell 命令，建议使用单独的虚拟环境。先生成表，再从表绘图。

```powershell
python -m pip install -r requirements.txt
$env:OPENBLAS_NUM_THREADS = '1'
$env:MKL_NUM_THREADS = '1'
$env:OMP_NUM_THREADS = '1'
python -B exact.py
python -B spectra.py
python -B filter_audit.py
python -B matched.py
python -B recover.py
python -B figures.py
tectonic -X compile --untrusted zero.tex
tectonic -X compile --untrusted zero_proofs.tex
```

| 程序 | 产物和核验内容 |
| --- | --- |
| [exact.py](exact.py) | [精确记录](exact.json)含 10 张小图的输入、双粒子解、零输入各分块特征多项式及最小根有理包围。另以符号代数核对分层公式和 15 组傅里叶矩。 |
| [spectra.py](spectra.py) | [计数角扫描](angles.csv)共 320 点。310 个内点两种矩阵的能量最大差小于 $2.6\times10^{-14}$，其余 10 个端点对照精确根区间。[49 张分层图](layers.csv)对应[1547 个对称分块](sector_minima.csv)，最大残差范数小于 $1.8\times10^{-13}$。 |
| [filter_audit.py](filter_audit.py) | [80 组算子检查](operators.csv)覆盖局部加权的导数、能量恒等式和试探态。迭代找到驻点，解析证明用全局极大点。 |
| [matched.py](matched.py) | [所有接触速率](contacts.csv)、[匹配阵列](matched.csv)、[长链稀释](dilution.csv)。长链的共同项直接消去。 |
| [recover.py](recover.py) | [重建记录](reconstruction.csv)从 $k=2$ 到 256，各取两档精度。$k=256$ 的单项式系数绝对值之和超过 $10^{190}$，实测噪声有可能被强烈放大。 |
| [figures.py](figures.py) | 只从数据表生成[层宽图](width.pdf)、[反例图](ambiguity.pdf)、[额外检查图](checks.pdf)，并附同名 PNG。 |
| [主稿源码](zero.tex)与[补充稿源码](zero_proofs.tex) | 参考文献和推导均在源码中，论文按双栏排版。 |

## 适用范围

上界给出阶数，常数没有优化。初态取稳态或有全支撑的分布，先做长时间极限。网络为静态、对称交换、两端全偏置。有限时间前因子、实测累积量的统计误差、一般长链的端点首项系数均未由这里的定理确定。若 $\varepsilon$ 与 $1/k$ 同时趋零，已知的不可区分范围下界为 $c\varepsilon/k$，上界为 $C\min(\varepsilon,1/k)$，联合最优阶仍开放。
