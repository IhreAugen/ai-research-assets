# 两个把手的曲面，绕行涨落最小能有多小

[英文稿，4 页](minimum.pdf) · [推导与计算机辅助证明，15 页](minimum_proofs.pdf) · [选题与文献核查](选题核查.md) · [复算入口](verify.py) · [数值结果](exact.json)

在有两个把手的闭曲面上跟踪一粒平衡布朗粒子。用四个正交归一的调和形式记录绕行，把结果写成四维向量 $Y_T$。任意时长 $T$ 的协方差都是 $T I_4$。如果只看方差，所有这些曲面给出的读数都一样。

再测四阶矩。对每张曲面先取长时间极限，然后才允许改变曲面和面积分布。本稿得到

$$
\min_g \lim_{T\to\infty} T\alpha_2(T)
=\frac{\log 2}{8\pi}
=0.02757945001908144917\ldots,\qquad
\alpha_2(T)=\frac46\frac{\mathbb E|Y_T|^4}{(\mathbb E|Y_T|^2)^2}-1.
$$

**取等条件是 Bolza 曲面的共形类与典范面积同时成立**。这里固定总面积为一，生成元为 $\Delta_g/2$，从面积平稳分布出发。方向平均超额峰度是 $3\alpha_2$，对应的最小长时系数为 0.08273835005724435。任意固定时长的最优曲面仍未知。

![经过极小点的一条周期曲线及其长时振幅](phase.png)

图中横轴 $t$ 是周期矩阵的实部参数，与实验时长 $T$ 无关。左轴是几何不变量，右轴是扣除共同波动后的长时系数乘以 1000。线连接[181 个区间计算值](slice.csv)，空心圈每隔 15 个格点标一次。全局证明覆盖六维周期区域。

## 1　扣除共同波动以后

设 $C_T$ 是四个绕行过程的二次协变差矩阵，$V_T=\operatorname{tr}C_T/4$。将面积写作 $r\,d\beta$，其中 $\beta$ 为典范概率面积。沿用[原题的长时分解](../2026-12-27%20开放问题与几何随机化/07%20绕行涨落与曲面几何/equilibrium_winding.tex#L179-L192)可得

$$
\lim_{T\to\infty} T\alpha_2(T)
=\underbrace{4\|r-1\|_{-1}^2}_{\lim_{T\to\infty}\operatorname{Var}(V_T)/T}
+\frac{\varphi(X)}{6\pi}.
$$

第一项只在 $r=1$ 时消失。扣掉它以后，最小值保持不变，同一 Bolza 共形类内的每种光滑正面积分布都能达到。$\|\cdot\|_{-1}$ 用典范度量的 $-\Delta_\beta$ 在零均值空间上的逆算子定义。面积改变不会改变归一化后的几何项。

## 2　几何结论与证据层次

设 $B$ 是曲线 $y^2=x(x^4-1)$ 的光滑紧化，$\varphi$ 是 Kawazumi–Zhang 不变量。

- **解析求值**　$\varphi(B)=K=3\log(2)/4$。把六个 Weierstrass 点投影到两张互补的椭圆商，商上的单点势相消，常数项留下 $-\varphi/6$。结合 Green 能量和一个交比，解出相邻与相对顶点的 Green 值分别为 $3\log(2)/16$ 和 $7\log(2)/16$。证明第二节不依赖数值求和。
- **独立数值核对**　按总指标求和至 96，包含一次纯轴项共 470,229 个三元组，余项小于 $10^{-34}$。另从截断乘积生成系数，按矩形枚举。两者均与解析值一致，见[截断差异](boxes.csv)及[文献对照](选题核查.md)。
- **全局最优性**　结合解析约化、局部 Hessian 界和计算机辅助区间检验，得到所有光滑亏格二曲面上 $\varphi(X)\ge K$，仅在 $B$ 取等。局部检验还给出非退化性。证明需要严格的浮点运算条件和完整的递归运行，未经过证明助手形式化或独立同行评议。

![互补椭圆商在六个分支值上的配对](fibers.png)

## 3　接近下界时能推断什么

$d_{\rm S}$ 取两条周期轨道之间的 Siegel 距离，线元见证明第九节。证明给出

$$
\varphi(X)-K \ge \min\left\{2^{-24},\frac{d_{\rm S}(X,B)^2}{31}\right\}.
$$

例如，若长时系数高出最小值不超过 $10^{-9}$，则 $d_{\rm S}(X,B)<0.000765$。若用的是未扣除共同波动的系数，另有 $\|r-1\|_{-1}<0.00001582$。这些是对长时极限的确定性推论。有限样本中还要单独处理截断误差和统计误差。

[第 11 项低速结论](../2026-12-30%20绕行方向平均与稳定范数/winding_proofs.tex#L1091-L1108)所需的唯一性、非退化性与对称性条件也得到满足。先平均方向、再优化曲面的绕行大偏差代价因此满足

$$
v^2/2-M_2(v)=\frac{\log 2}{64\pi}v^4+O(v^6).
$$

足够小的正速度下最优共形类仍为 $B$。这里没有计算适用速度的数值阈值，也没有断言正速度下的最优面积一定是典范面积。

## 4　如何排除其余曲面

1. 把问题写到周期矩阵的六个实坐标上。按三元指标的公因子组合 Fourier 级数，界住非轴项尾和。对纯轴项先优化相位，排除大周期端和薄带。两处[外部检查](outer.csv)计 2,019 个终止区域。
2. 在约化后的 Bolza 点周围取半径 $1/1000$ 的坐标立方体。局部对 $F_0=\det(\operatorname{Im}\Omega)(\varphi-K)$ 做估计。[64 个顶点矩阵](vertices.csv)控制仿射部分，另计非线性余项和整个邻域的级数尾。[448 个加强检验](stability.csv)约束每个坐标和 Siegel 距离。
3. 将其余区域的检查水平提高至 $K_+=K+2^{-24}$。比较 $F_+=\det(\operatorname{Im}\Omega)(\varphi-K_+)$ 的值，或利用未知驻点处的一阶条件做反向 Taylor 估计，或排除实部导数为零。完整遍历共 **2,303,733** 个节点，[记录](closure.json)中的 **1,151,867** 个终止区域无一遗漏。计算从头重建整棵树，单看数量不能验证覆盖。
4. 邻域边界上 $\varphi-K\ge 9/134000000>2^{-24}$。如果邻域及其共轭的投影以外还有低值点，剩余紧集的最小点就会给出另一个低值驻点。这一步把驻点排除推广到全部近取等曲面。

![全域检验的深度分布和独立复查的余量](covering.png)

图下半部对19 种非空的阶数与判据组合各选该次运行记录中余量最小的一个区域，用 216 位 Arb 直接计算相位、指数和完整 Hessian 逐项上界。它与递归程序共用非轴尾项界。纵轴是各自判据的余量，不能解读为曲面的函数值差。

## 5　复算与验收

在仅复制本目录的 Python、C 和 TeX 源码的独立目录内运行。验证程序会重新写入同名数据。以下是本次核验环境。

- Python 3.12.16，python-flint 0.9.0，SymPy 1.14.0，NumPy 2.5.5，Matplotlib 3.11.2。保留 Python 断言。没有随机输入。
- C11 编译器使用 Zig 0.13.0 的 cc 驱动。设置环境变量 COVER_CC 为编译器可执行文件的路径，路径内无需附加参数。若未指定，[编译脚本](cover.py)依次尝试 cc、clang、gcc 和 zig。要求 IEEE 754 binary64、就近舍入、渐进下溢，禁止快速数学、表达式重排和浮点融合。请保留脚本内的编译选项。
- Tectonic 0.17.0、RevTeX 4.2。本次固定 SOURCE_DATE_EPOCH 为 1798416000。换字体、库或编译器后，文件字节和自适应树形可能变化。

~~~sh
python -B verify.py
python -B figure.py
tectonic -X compile --untrusted minimum.tex
tectonic -X compile --untrusted minimum_proofs.tex
~~~

快速检查可运行 “python -B verify.py --local”。它会跳过六维递归覆盖、临界区域复查和最终审计，不能据此认定全局结论。完整运行时若遇到未裁决区域、深度上限、精度不足或异常算术，程序会失败。

| 入口 | 输出与复核目标 |
|---|---|
| [quotients.py](quotients.py) | [15 对顶点](pairs.csv)、[精确关系和特殊值](exact.json) |
| [bolza.py](bolza.py)、[boxes.py](boxes.py) | [各阶和与余项](shells.csv)、[总指标截断](bolza.json)、[矩形截断](boxes.csv)。“global_quartic” 两项保留只使用已知下界和试探点时的区间，最终四次系数见 exact.json |
| [hessian.py](hessian.py) | 原周期处的[两个 Hessian 块](hessian.csv)与[梯度检查](critical.json) |
| [period.py](period.py)、[outer.py](outer.py) | [辛变换](period.json)、[十六进制常数](units.csv)、[外部区域](outer.csv) |
| [center.py](center.py)、[stability.py](stability.py) | [84 个导数](derivatives.csv)、[非线性误差](variation.csv)、[局部信息](neighborhood.json)、[距离界](barrier.json)及两组顶点检验 |
| [coeff.py](coeff.py)、[cover.c](cover.c)、[cover.py](cover.py) | [统一余项](tails.csv)、[分层计数](cover.csv)、[终止情况](closure.json)、[最小余量区域](examples.csv) |
| [recheck.py](recheck.py)、[audit.py](audit.py) | [单独重算](rechecks.csv)及[一致性检查](audit.json)，本次审计 1,090 行表格、七份 JSON，拒绝 41 种单字段破坏 |
| [slice.py](slice.py)、[figure.py](figure.py) | [剖面底表](slice.csv)、[周期剖面](phase.pdf)、[分支配对](fibers.pdf)、[覆盖情况](covering.pdf)及 PNG 预览 |

可编辑稿件为 [minimum.tex](minimum.tex) 和 [minimum_proofs.tex](minimum_proofs.tex)。区间证据以源码、参数和重跑输出为准。建议首先复核第二节的商映射常数、第四节的组合系数、第八节的驻点排除和第九节的浮点保护及边界论证。
