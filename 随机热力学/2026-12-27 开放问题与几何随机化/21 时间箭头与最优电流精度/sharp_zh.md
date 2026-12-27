# 固定熵产生率与最优电流精度后，时间方向还能有多容易辨认？

这份说明配合[英文补充材料](supplement_sharp.pdf)与[可复现脚本](check_sharp.py)阅读。公式编号沿用补充材料。研究对象是平稳、遍历、不可逆的过程，所有状态变量在时间反演下均为偶变量。跳链有有限个状态，边双向可走。扩散定义在连通、紧致、无边界的光滑流形上，系数光滑且一致椭圆。不同模型的椭圆性常数、跳率上限可以不同。

## 先看物理问题

拿到一段完整录像，正放和倒放的先验概率各一半。最好的判断方法仍会犯错。把最小误判概率乘以二得到 $B(t)$，取值从 0 到 1。若长时间仍难判断，面积 $\tau=\int_0^\infty B(t)\,dt$ 就大。给定熵产生率 $\sigma$ 与最优电流相对方差 $P$，这个面积还有多大变化空间？

这里 $P$ 越小表示电流越精确。若某电流的长期均值率和方差率为 $j,V$，则 $P$ 是所有 $j\ne0$ 的反对称加性电流中 $V/j^2$ 的下确界。熵以 $k_{\mathrm B}$ 为单位，$P$ 与 $\tau$ 都有时间量纲。

物理上可以把同一额外方差分给两个方向。沿驱动方向改变局部时钟，额外方差对误判面积的贡献系数可以达到 1。沿横向改变驻留密度，再把横向弛豫率调到恰当尺度，这个系数会降到 $2\sqrt3-3\approx0.46410$。环面上两个方向可以独立调节，所以两个极端之间的值也都能实现。

## 零截止的完整答案

令 $\gamma=2\sqrt3-3$。在 $\sigma>0$ 与 $P>2/\sigma$ 固定时，式 (S20)–(S21) 给出

$$
\tau_{\min}=\frac{2}{\sigma}+\gamma\left(P-\frac{2}{\sigma}\right).
$$

| 过程 | $\tau$ 的完整取值区间 | 实现 |
|---|---|---|
| 光滑椭圆扩散 | $[\tau_{\min},P]$ | 二维环面 |
| 有限跳链 | $(\tau_{\min},P]$ | 两个三角环共六态 |

若 $P=2/\sigma$，扩散只能有 $\tau=P$，恒定驱动的均匀环即可实现。不可逆有限跳链没有满足这个边界条件的模型。六态是足够的构造规模，本文没有论证最少需要多少状态。

下端点在两类中的差别来自式 (S24)。在 $U$ 加权均值为零的子空间令 $Df=\mu-U/E$，$E=\sigma/4$。达到下界要求

$$
Uf=v_*(\mu-U/E),\qquad Af=0,\qquad
v_*=\frac{1}{2(10+6\sqrt3)}.
$$

图对应的度量图表示里，$\mu$ 集中在顶点，$U$ 分布在边内部。上式右边有无法被左边匹配的顶点原子。光滑扩散的两种测度可以有相同支撑，式 (S25)–(S26) 用泊松核作驻留密度，横向电导由一次积分确定，使上述条件严格成立。

### 给定一个目标值，怎样反求六态网络？

写 $a_\epsilon=\operatorname{artanh}(\epsilon)/\epsilon$、$\bar d=\sigma/(2a_\epsilon)$ 和 $c=10+6\sqrt3$。先解 $2a_{\epsilon_*}/\sigma=P$，再在 $0<\epsilon\le\epsilon_*$ 上求解式 (S45)

$$
\tau=\frac{1}{\bar d}
+\left(P-\frac{1}{\bar d}\right)
\frac{2+c}{2c}
\left(1-\frac{1}{\sqrt{1+2c+c^2\epsilon^2}}\right).
$$

它沿这条路径严格递增，因此二分法即可。由式 (S43) 选任一足够小的 $q$，再取

$$
\begin{aligned}
J&=\frac{\bar d q(1-q)}{2v_*},\\
p&=q+\sqrt{(P-1/\bar d)[\bar d q(1-q)+J/2]},\\
d_1&=\frac{\bar d q}{p},\qquad
d_2=\frac{\bar d(1-q)}{1-p}.
\end{aligned}
$$

两个三角环的平稳质量分别为 $p_1=p$、$p_2=1-p$，每环三个顶点等分。第 $i$ 环顺逆时针速率为 $d_i(1\pm\epsilon)/(2\epsilon^2)$。从该环任一顶点向另一环对应顶点的速率为 $J/p_i$。当偏置趋于零时，$\sigma,P$ 始终保持给定值，$\tau-\tau_{\min}=O(\epsilon^2)$，环内速率则按 $\epsilon^{-2}$ 发散。若另加统一的速率上限，这个逼近序列就不能直接使用。

例如 $\sigma=4,\ P=0.58$ 时，可取区间的中点 $\tau=0.5585640646$。选 $q=0.15$ 得 $\epsilon\approx0.44281638$、$p\approx0.48740272$、$J\approx4.84028344$、$d_1\approx0.57292478$、$d_2\approx3.08700210$。脚本用完整六态矩阵重新积分，得到 $0.55856406460551$。

## 指数截止时的两矩问题

若录像时长 $T$ 服从速率 $\lambda>0$ 的独立指数分布，则

$$
b_\lambda=\lambda\int_0^\infty e^{-\lambda t} B(t)\,dt,\qquad
P_\lambda=\inf_{j\ne0}\frac{\mathbb E[\operatorname{Var}(J_T\mid T)]}{j^2\,\mathbb E T}.
$$

先在给定时长下取方差，才不会把录像时长本身的随机性也记成电流噪声。定义

$$
x=\lambda P_\lambda,\quad m=\frac{x}{2+x},\quad
k=1+\frac{\sigma}{\lambda},\quad m_*=\frac{1+\sqrt3}{3},
\quad \phi(t)=1-\sqrt{\frac{1-t}{1+3t}}.
$$

此处 $\phi$ 的自变量 $t$ 是谱坐标。正算符 $(D+\lambda M)^{-1}U$ 的谱值记为 $v$，它对应 $t=(1+4v)^{-1}$。取常数源生成的概率谱测度，正文的谱界化为

$$
\mathbb E t=m,\qquad \mathbb E (1/t)=k,\qquad
b_\lambda\ge\mathbb E\phi(t).
$$

因此 $mk\ge1$。式 (S5)–(S7) 把精确下确界分为三种情况。

| 参数 | $b_\lambda$ 的下确界 | 能否取到 |
|---|---|---|
| $mk=1$ | $\phi(m)=1-1/\sqrt{1+2x}$ | 扩散可以，有限跳链没有这组参数 |
| $mk>1,\ m\ge m_*$ | $\phi(m)$ | 两类都只能逼近 |
| $mk>1,\ m<m_*$ | 下方的两点加权平均 | 扩散可以，有限跳链只能逼近 |

最后一行唯一的两个切点满足 $0<t_1<m<t_2<1$。令 $p=\sqrt{(1-t_1)/(1+3t_1)}$，$q=\sqrt{(1-t_2)/(1+3t_2)}$。此处的 $p,q$ 仅用来求切点，与三角环构造独立。联立

$$
t_2=\frac{m-t_1}{1-kt_1},\qquad
pq[3(p^2+3pq+q^2)+2]=1.
$$

实现时可把 $t_1$ 的求根区间取为 $[0,\min(1/2,(1-m)/(k-1))]$。脚本在 $m\le1/2$ 时改用 $t_2\in[1/2,m_*]$ 求根，再由 $t_1=(t_2-m)/(kt_2-1)$ 反推小切点，以减少 $k$ 很大时的相消误差。相应下确界为

$$
b_{\min}=
\frac{(t_2-m)\phi(t_1)+(m-t_1)\phi(t_2)}{t_2-t_1}.
$$

为什么两个点就够？把谱概率 $d\mathcal N$ 改为 $dQ=d\mathcal N/(kt)$ 后，$Q$ 的一阶、二阶矩都固定了。每个二次多项式的期望于是都已知。若有二次函数从下方托住 $F(t)=t\phi(t)$，且恰在两个可行点与它相切，下界就由这两个点实现。式 (S10)–(S11) 用三阶导数的单次变号证明它确实是全局下支撑，随后式 (S14)–(S19) 构造对应的光滑扩散。仅得到标量谱测度还不足以证明物理模型可达。

在 $m\ge m_*,mk>1$ 的分支，一个极小的驻留质量可以承担有限比例的熵产生。式 (S38)–(S39) 的六态路径中，第一环的平稳质量趋于零，但它分担的熵产生比例趋于 $(k-1/m)/(k-1)>0$。这是该分支只能逼近下确界的一个具体图像。

当 $\lambda\downarrow0$ 且 $P_\lambda\to P>2/\sigma$ 时，$t_1\sim\lambda/\sigma$，$t_2\to m_*$。两点公式给出 $b_{\min}/\lambda\to\tau_{\min}$。零截止的取等和完整区间另有直接构造。

## 复现与核查范围

在本目录运行以下命令即可复现数值和符号检查，并重新编译补充材料。

```powershell
python check_sharp.py
tectonic -k --keep-logs supplement_sharp.tex
```

若需自行指定零截止的三元组，可调用脚本中的两个函数。下面的例子会输出偏置、第一环质量、两个 $d_i$、连接通量以及由六态矩阵重新积分得到的 $\tau$。

```python
from check_sharp import solve_bias, chain_zero

sigma, P, tau = 4.0, 0.58, 0.5585640646055101
eps = solve_bias(sigma, P, tau)
model = chain_zero(sigma, P, eps)
print(eps, model["p"], model["d"], model["J"], model["measured"])
```

这是双精度浮点计算。若 $\sigma P$ 极大，$\epsilon_*$ 会过于接近 1，双精度可能无法分辨，此时需要更高精度。脚本只使用 CPU、Python 标准库、NumPy、SciPy 与 SymPy。当前验证环境为 Python 3.13.5、NumPy 2.1.3、SciPy 1.15.3、SymPy 1.13.3。重新运行会更新[数值记录](sharp_checks.json)。Tectonic 首次编译可能需要获取 REVTeX 等宏包。[英文源文件](supplement_sharp.tex)不依赖外部图表或参考文献数据库。

- `identities` 记录 28 项符号恒等式。`moments` 检查 28 组切点，每组用 6001 个网格点辅助核查全局下支撑。
- `tori` 用 64 至 512 个横向网格点离散周期散度算子，直接计算全部离散谱。`networks` 用完整的六阶精度矩阵与复倾斜矩阵计算，并与式 (S38)、(S45) 比较。
- `interval` 对 $\tau_{\min}$ 至 $P$ 距离的 15%、50%、85%、100% 四个目标取值分别构造六态网络和混合环面。纵向保留 100 个正频率及其共轭模，横向用 512 个网格点。
- `parameter_tests` 用 15 组零截止和 21 组正截止模型检验公式，并在 $\lambda=10^{-1},\ldots,10^{-7}$ 检验 $b_{\min}/\lambda$ 的零截止极限。该组测试保持 $\sigma=4,P_\lambda=0.58$，每个 $\lambda$ 对应各自的优化问题。
- 解析证明依赖正文给出的谱不等式和 $\tau\le P$。数值计算核查构造与归一化因子，不能单独证明连续谱不等式或全域最优性。
