# 弱驱动下，隐藏网络的复杂度何时影响最低熵产生？

配套英文稿为 [weak.pdf](weak.pdf)，高精度 CPU 复验见 [verify.py](verify.py)。记号延续另一篇 [固定驱动研究](../finite/derivation_zh.md)，这里的 $d$ 与 $g$ 均为无量纲观测参数。

## 1. 物理图像和定量结论

设一条平稳二值记录的平均翻转率已归一到 1。无翻转概率曲线为

$$
G(t)=e^{-(1+g)t}\left[\cosh(\omega t)+\frac{g}{\omega}\sinh(\omega t)\right],\qquad
\omega=\sqrt{g^2-d^2},\quad 0<d<\min(1,g).
$$

$d^2=1-G''(0)$ 衡量短时返回的缺失。两种机制同时受约束。可见跃迁必须以相反方向的不平衡通量压低立即返回的概率。隐藏跃迁又必须在长时间不翻转时保持足够快的概率衰减。两类跃迁分别贡献熵产生。

四态参考模型的成本为

$$
U=2d[\operatorname{artanh}d+\operatorname{artanh}(d/g)]
 =2(1+1/g)d^2+\frac23(1+1/g^3)d^4+O(d^6).
$$

固定 $g>0$，令 $d\downarrow0$。若 $V_N$ 表示占用至多 $N$ 个微观态、保留所有时窗内整段观测律的熵产生率下确界，本稿证明

$$
V_N=U-\Gamma G_{\lfloor N/2\rfloor}d^4+o(d^4),\qquad
\Gamma=(1+1/g)^2 .
$$

余项除以 $d^4$ 后对 $N\ge4$ 一致趋零，包括任意有限状态数的下确界 $N=\infty$。其中双层、三层和无限制的增益分别为

$$
G_2=0,\qquad
G_3=\frac{[1-\sqrt{(1+g)/3}]_+^2}{2g},\qquad
G_\infty=\frac{[3-\sqrt{1+4g}]_+^2}{24g}.
$$

因此无限制四阶节省系数也等于 $(1+g)^2c^2/(6g^3)$，其中 $c=[(3-\sqrt{1+4g})/2]_+$。当 $0<g<2$，每增加一对隐藏态都会严格改善最优四阶系数，任意固定状态数都达不到无限制系数。当 $g\ge2$，四阶节省为零。这描述的是 $d\to0$ 的系数。固定驱动下六态与七态的精确分界为 $g_{\rm s}(d)=2+51d^2/40+O(d^4)$，所以 $g=2$ 仍可有高阶节省。

![四阶节省占参考模型四阶成本的百分比](gains.png)

## 2. 为什么可以比较任意维数的实现

把生成元分成可见块 $M$ 与杀死块 $T=Q-M$。在参考模型的常数与中心化相位基中，

$$
Q_0=\begin{pmatrix}0&0\\0&-2h\end{pmatrix},\qquad
M_0=\begin{pmatrix}1&-d\\d&-1\end{pmatrix},\qquad h=1+g.
$$

窗口密度用 $e_1^\top e^{T_0 t_0}M_0\cdots M_0e^{T_0t_k}e_1$ 给出，$T_0=Q_0-M_0$。它保留停留时间之间的相关性。对任意实现，记 $F_{ij}=\pi_iQ_{ij}$，以双向有序边求和，

$$
a_{ij}=\frac{F_{ij}+F_{ji}}2,\qquad
y_{ij}=\frac{F_{ij}-F_{ji}}{F_{ij}+F_{ji}},\qquad
c_{ij}=a_{ij}\sqrt{1-y_{ij}^2}.
$$

令 $R_A=\sum_A(a-c)$，$A$ 取可见边或隐藏边。逐边展开可得

$$
\sigma_A=2\sum_A a y\operatorname{artanh}y
\ge 4R_A+\frac16\sum_A a y^4.
$$

其中的四阶残差正是把同一净流分摊到较短的内部步长时能够节约成本的来源。

写 $s=\sqrt{1-d^2},\ \zeta=g-\omega$，$m_i=\sum_{j:(i,j)\in v}a_{ij}$。与整数状态预算分开，这里的 $m$ 表示概率测度。由全记录可知 $\pi M^{2k}\mathbf1=s^{2k}$ 且 $\pi e^{Tt}\mathbf1=G(t)$，故 $M$ 的谱半径至多 $s$，$T$ 的最大特征值实部至多 $-1-\zeta$。在各双向连通分量上选正的 Perron 向量，由配方可用双向平稳通量的几何平均控制交叉项，得到两个正半定二次型

$$
B_v(w)=s\,\pi w^2-\sum_v c w_i w_j,
$$

$$
B_h(w)=m w^2-(1+\zeta)\pi w^2+
\sum_h(a-c)w_i^2+\tfrac12\sum_h c(w_j-w_i)^2.
$$

取 $w=1$ 给出 $R_v\ge1-s,\ R_h\ge\zeta$。这已把二次项固定住。考虑 $\sigma\le U+O(d^4)$ 的序列就足以研究最小值，因为参考模型始终可用。此时
$B_v(1)+B_h(1)+\sum a y^4=O(d^4)$，
$\sum_v a y^2=d^2+O(d^4)$，$\sum_h a y^2=d^2/g+O(d^4)$。这些估计完全不需要总活动率有上界。

## 3. 投影得到由记录约束的坐标

仅有参考模型的两维表示，并不保证任意隐藏网络都保持一个两维不变子空间。设 $\mathcal A$ 是 $Q,M$ 生成的含单位矩阵的代数，在 $L^2(\pi)$ 中取

$$
\mathcal W=\mathcal A\mathbf1,\quad
\mathcal N=\{w\in\mathcal W:\pi A w=0,\ \forall A\in\mathcal A\},\quad
\mathcal S=\mathcal W\cap\mathcal N^\perp .
$$

$\mathcal W$ 与 $\mathcal N$ 都在 $Q,M$ 下不变。商空间的作用可由向 $\mathcal S$ 的正交压缩实现。对过去、未来观测词的配对表，参考表示给秩至多 2，常数与瞬时翻转给子式 $-d^2\ne0$，故 $\dim\mathcal S=2$。

记 $b=M\mathbf1,\ \bar b=M^\dagger\mathbf1$。把 $b$ 投影到 $\mathcal S$，减去常数 1 后归一为 $x$，方向选 $\langle x,b\rangle_\pi>0$。商空间中的矩阵词严格给出

$$
\pi x=0,\quad \pi x^2=1,\quad
\langle x,b\rangle=d_1,\quad
\langle x,\bar b\rangle=-d_2,\quad d_1d_2=d^2,
$$

$$
\langle x,Mx\rangle=-1,\qquad \langle x,Qx\rangle=-2h .
$$

于是令 $D_x=mx^2-1$，$\Delta x=x_j-x_i$，有

$$
2D_x=\sum_v a(x_i+x_j)^2,\quad
4g-2D_x=\sum_h a(\Delta x)^2,\quad
\sum_h a y\Delta x=2\sum_v a yx_i=d_1+d_2\ge2d .
$$

隐藏边上的柯西不等式被迫接近饱和，得 $D_x=O(d^2)$，且

$$
\sum_h a[y/d-\Delta x/(2g)]^2=O(d^2),\qquad
\sum_v a[y/d-x_i]^2=O(d^2).
$$

令 $X_i=\epsilon_i x_i$，$\epsilon_i$ 为微观态对应的可见符号。这个乘号使可见翻转前后的 $X$ 几乎相等。由可见边四阶矩界与上述平方估计，$X$ 在 $m$ 下有子列弱极限 $p$，二阶矩一致可积，$pX^2=1$，且 $pX^4\le\liminf\sum_v a(y/d)^4$。两符号的条件极限相同，因此总状态数 $N$ 时，$p$ 的原子数至多为 $\lfloor N/2\rfloor$。

由 $B_v$ 的柯西不等式，$m$ 与 $\pi$ 的总变差为 $O(d^2)$。进一步对有界 Lipschitz 函数 $k(X)$，因 $B_v(k)=O(d^2)$，故 $B_v(1,k)=O(d^3)$，从而

$$
\frac{(m-\pi)k}{d^2}\longrightarrow\tfrac12 p[(X^2-1)k].
$$

这个由可见翻转相关性确定的二阶测度差，是本模型与重置型更新过程之间的关键区别。

## 4. 隐藏流极限如何给出四阶下界

定义记录隐藏步长的有限测度

$$
\nu_d=\tfrac12\sum_h a_{ij}(X_j-X_i)^2\delta_{(X_i,X_j)},\qquad
Df(u,v)=\frac{f(v)-f(u)}{v-u},
$$

对角线上取 $Df(u,u)=f'(u)$。$\nu_d$ 的总质量趋于 $2g$。对子列取模糊极限 $\nu$，即先仅对紧支撑连续函数要求收敛。把平稳性用于带符号的测试函数 $\epsilon_i f(X_i)$，除以 $d$，利用上一节的两个平方界，得到

$$
\int Df\,d\nu=2g\,p[Xf(X)] .
$$

起初取 $f'$ 光滑且紧支撑，此时 $Df$ 在无穷远趋零。$f=1$ 给 $pX=0$。令非负导数逐渐增至 1 与 $3x^2$，原函数均从零开始积分。两次单调收敛分别给出总质量恰为 $2g$ 和

$$
\int(u^2+uv+v^2)d\nu=2g\,pX^4 .
$$

第一式排除了在状态数或速率无界时损失隐藏步长总能量的可能。

令 $U_0=X^2-1,\ V=p U_0^2$，定义
$\mathcal E_\nu(f,k)=\int Df Dk\,d\nu$，
$\mathcal E_\nu(f)=\mathcal E_\nu(f,f)$，
$D_\nu=\int(u-v)^2d\nu$。立刻得到

$$
D_\nu+3\mathcal E_\nu(U_0)=8g(1+V).
$$

把 $f$ 换成 $xk(x)$ 又得
$\int(k(u)+k(v))d\nu=4g p(X^2 k)-\mathcal E_\nu(U_0,k)$。
隐藏边的比值 $(y/d)/\Delta x$ 在步长平方权重下均方趋于 $1/(2g)$，随边一起取弱极限并截断非负四次幂，因此

$$
\liminf\sum_h a(y/d)^4\ge \frac{D_\nu}{8g^4}.
$$

用 $1+d^2 k(X)$ 测试隐藏二次型，前述两端点公式和测度差给

$$
\frac{B_h(1,k)}{d^2}\to
\frac{1+1/g}{2}p(U_0 k)-\frac{\mathcal E_\nu(U_0,k)}{8g^2},
\qquad B_h(k)\to\mathcal E_\nu(k).
$$

由于 $B_h(1+d^2k)\ge0$，可把 $B_h(1)$ 的下界带回标量不等式，减去参考成本并除以 $d^4$，得到

$$
\liminf\frac{\sigma-U}{d^4}\ge
\frac{1+1/g^3}{6}V-\frac{\mathcal E_\nu(U_0)}{16g^4}
-4(1+1/g)p(U_0 k)
+\frac{\mathcal E_\nu(U_0,k)}{g^2}-4\mathcal E_\nu(k).
$$

此处先完成弱收敛，再用光滑截断把测试函数扩展到二次增长。合法性来自极限 $p$ 的四阶矩有限和 $\nu$ 的二阶矩有限。取

$$
k=\frac{U_0}{8g^2}-\frac{1+1/g}{2}f,
$$

利用平方配方，涉及 $\mathcal E_\nu(U_0)$ 与混合能量的项全部消去，得到核心下界

$$
\boxed{\displaystyle
\liminf\frac{\sigma-U}{d^4}\ge
-\Gamma\big[\beta V-2p(U_0 f)+\mathcal E_\nu(f)\big],\qquad
\beta=\frac{2-g}{6g}.}
$$

## 5. 为什么一维最近邻图就能达到这条下界

定义尾矩函数
$M_p(x)=2g\int_{(x,\infty)}t\,p(dt)$。如果按 $\nu/(2g)$ 抽取一条线段，再在这条线段上均匀取一点，这个点的密度为 $M_p/(2g)$。这是上面的差商恒等式应用于原函数，概率论中称零偏变换。区间上导数的平均平方不小于均值的平方，故

$$
\mathcal E_\nu(f)\le\int M_p(x) f'(x)^2 dx.
$$

当 $p$ 由 $l$ 个节点 $x_1<\cdots<x_l$ 构成，$M_p$ 在相邻节点间为常数 $M_i$。给定节点值，线性插值让右端最小。因此考虑正的最近邻拉普拉斯算符 $H_p$，其能量为

$$
\mathcal E_p(f)=\sum_{i=1}^{l-1}\frac{M_i}{d_i}(f_{i+1}-f_i)^2,\qquad
d_i=x_{i+1}-x_i,\qquad H_p X=2g X .
$$

在零均值子空间令 $f_p=H_p^{-1}U_0$，则

$$
G(p)=\beta V-\langle U_0,f_p\rangle_p
=\min_f[\beta V-2p(U_0 f)+\mathcal E_p(f)],
\qquad
G_m=\sup_{\#p\le m}G(p).
$$

负号要注意。把能量上界代入核心下界，会得到 $-\Gamma G_m$ 的合法下界。逆算符项能够用尾和直接计算，

$$
\langle U_0,f_p\rangle_p=
\sum_{i=1}^{l-1}\frac{d_i}{M_i}
\left[\sum_{j>i}p_j(x_j^2-1)\right]^2 .
$$

### 精确恢复构造

任取有限零均值、单位方差分布 $p$，允许偏斜。可见正负符号各复制一份节点，条件权重相同，可见跃迁只换符号。取 $Z(t)=p e^{tX}$，令

$$
s^2 Z(a) Z(-a)=1,\quad
c=\tfrac12\log[Z(-a)/Z(a)],\quad
b_i^\epsilon=s e^{\epsilon(a x_i+c)} .
$$

两侧均值严格为 1，配对乘积严格为 $s^2$，且 $a=d+O(d^3)$，$c=O(d^3)$。在每个符号内用相邻通量 $A_i,B_i$，记 $\Delta_i=b_{i+1}^\epsilon-b_i^\epsilon$，递推

$$
A_i-B_i=\sum_{j\le i}p_j(b_j^{-\epsilon}-b_j^\epsilon),
$$
$$
A_i\Delta_i-B_{i-1}\Delta_{i-1}
=p_i[(b_i^\epsilon-h)^2-\omega^2].
$$

第一式是平稳条件，第二式规定可见速率的局部漂移。最后一行由前面各行求和自动满足。除以 $\epsilon d$ 取极限，两向通量都趋于 $M_i/d_i>0$。所以每个固定节点分布在充分小的正 $d$ 下都给出有限正速率。最重要的是 $M b=s^2\mathbf1,\ Qb=-2h(b-\mathbf1)$ 在每个微观态逐点成立，故整个窗口律在每个允许的正 $d$ 下都精确一致。

恢复中 $B_v(1)=0$。最近邻内部图是树，杀死生成元与几何对称化矩阵对角相似，最低模精确对应无翻转衰减率。令 $K_d$ 为隐藏二次型矩阵，有

$$
K_d\mathbf1=d^2[(1+1/g)U_0/2-H_pU_0/(8g^2)]+O(d^3).
$$

取 $f=f_p$，上面的 $k$ 正好消去阶数 $d^2$ 的项。由于固定节点图上 $K_0=H_p$ 的非常数模有正谱隙，测试向量的二次型松弛仅为 $O(d^6)$。标量熵不等式的余项也是 $O(d^6)$。因此该构造达到 $U-\Gamma G(p)d^4+o(d^4)$，从而有限维下界恰好可达。

## 6. 求解增益问题及其状态数渐近

当 $g\ge2$ 时 $\beta\le0$，最大增益零，由等权 $\pm1$ 取得。若只有两个节点，$U_0$ 与 $X$ 成比例，故任意 $g>0$ 都有 $G(p)=-(1+g)V/(6g)\le0$。

以下取 $0<g<2$。设

$$
\kappa=\frac{3-\sqrt{1+4g}}{8g},\quad
\lambda=\frac1\kappa,\quad L=\lambda-4g,\quad
\alpha=\frac{2g}{L},\quad B=\sqrt{\frac\lambda L}.
$$

$\kappa$ 是 $\beta-2\kappa+8g\kappa^2/3=0$ 的较小根。核心下界中取 $f=\kappa U_0$，利用 $D_\nu+3\mathcal E_\nu(U_0)=8g(1+V)$，得到

$$
\liminf\frac{\sigma-U}{d^4}\ge
-\Gamma\frac{8g\kappa^2}{3}+\frac{\Gamma\kappa^2}{3}D_\nu .
$$

故可能节省的上限为 $G_\infty=8g\kappa^2/3$。对任意有限 $p$ 还存在精确分解

$$
G_\infty-G(p)=\frac{\kappa^2}{3}\sum_i M_i d_i^3
             +\mathcal E_p(f_p-\kappa U_0).
$$

第一项是把连续变化的斜率替换成每段平均值的损失，第二项是二次坐标没有按单一速率松弛的损失。两项均非负。

### 极限分布

若一列任意隐藏实现达到无限制的最优四阶系数，则 $D_\nu=0$，步长能量测度集中在对角线上。对测试函数 $f=\kappa U_0$ 做任意光滑紧支撑扰动并取一阶条件，

$$
\lambda p(U_0 f)=\int 2x M_p(x) f'(x) dx,
\qquad (\lambda-Lx^2)p(dx)=2M_p(x)\,dx .
$$

第二式由 $dM_p=-2gx\,p(dx)$ 分部积分得到。非负性迫使支撑在 $[-B,B]$。内部的一阶微分方程唯一确定归一化解

$$
p_*(dx)=\frac{(1-x^2/B^2)^{\alpha-1}}{B\,\mathrm B(1/2,\alpha)}
\mathbf1_{\{|x|<B\}}dx .
$$

尾函数在端点趋零，故无端点原子。这里是投影后的可见速率坐标的最优分布，对真实微观机制的状态数或拓扑没有作可识别性断言。

### 有限最优点及严格层级

用 $f=t U_0+b$ 作试探，$b$ 光滑紧支撑，$t=3/(8g)$ 时 $V$ 的系数严格为负，所以极大序列的四阶矩有界。弱极限保持均值、方差和原子数上限。$V$ 在极限下半连续，负系数给出所需的上半连续方向。其余部分由 $M_p$ 的几乎处处收敛处理。选 $b$ 使极限上的插值近似 $f_p$，即可证明每个有限预算的极大值存在。若取 $t=\kappa$，$V$ 的系数消失，一阶扰动又强制所有接近 $G_\infty$ 的节点分布趋于 $p_*$。

设极大分布已有至少三个节点，令 $f=f_p$ 的线性插值斜率为 $v_i$，$I(x)=\int_{x_1}^x f'^2$。对质量、位置求驻值，用二次多项式 $P$ 代表前三个矩约束的乘子。定义

$$
W(x)=\beta U_0^2-2U_0 f+2g x I(x)-P(x).
$$

旧节点处 $W(x_j)=0$，而内点的左右导数满足

$$
W'_+(x_j)=\frac{M_{j-1}}{p_j}(v_j-v_{j-1})^2,\qquad
W'_-(x_j)=-\frac{M_j}{p_j}(v_j-v_{j-1})^2 .
$$

至少一个斜率改变，因为仿射 $f$ 无法在三个不同节点上满足 $H_p f=U_0$。故相邻间隙中存在 $W(y)>0$ 的新点。在此加入小质量，调整三个旧节点的质量保持约束。零质量时新点上的最优 $f$ 恰为线性插值，增益的一阶变化就是 $W(y)>0$。两点到三点由下式直接保证。因此 $G_{m+1}>G_m$。

三节点时，分解 $U_0=bX+Q_2$，$b=pX^3$。$Q_2$ 是正交于 $1,X$ 的唯一方向，记其特征值为 $\ell>2g$。若中点为 $y$，令 $R=\ell/(\ell-2g)$，代入两端特征方程得

$$
G=-\frac{1+g}{6g}b^2+
 (R-1)(\beta-1/\ell)(1+by-y^2).
$$

用 $1+by-y^2\le1+b^2/4$ 可知正增益最大时 $b=y=0$，即节点为 $0,\pm\sqrt R$，外点总质量 $1/R$。最优 $R=\sqrt{3/(1+g)}$，给出第一节所列 $G_3$。

### 最优离散损失

对于 $m$ 个节点、$n=m-1$ 个间隙，Hölder 不等式给

$$
n^2\sum_i M_i d_i^3\ge \left(\int M_p^{1/3}\right)^3.
$$

极大序列趋于 $p_*$，Fatou 引理给出损失常数下界。反向取 $[-1,1]$ 上密度正比于 $[(1-y^2)^\alpha+\delta]^{1/3}$ 的等概率节点，最大间距在端点，$\delta>0$ 固定。将节点缩放成 $x_i=b_n y_i$，其中 $b_n^2=\lambda/[L+2g(y_1-y_0)]$，$P_i=\lambda-Lx_i^2$。内点向右和向左的速率分别取

$$
r_i^+=\frac{P_i-2g x_i d_{i-1}}{d_i(d_i+d_{i-1})},\qquad
r_i^-=\frac{P_i+2g x_i d_i}{d_{i-1}(d_i+d_{i-1})},
$$

端点只向内跳，速率 $2g b_n/d_0$。该链精确有 $H X=2g X,\ H U_0=\lambda U_0$，所以其平稳分布恰好零均值、单位方差，且精确分解的第二项为零。先 $n\to\infty$ 再 $\delta\downarrow0$，可达

$$
(m-1)^2(G_\infty-G_m)\longrightarrow
 K_g=\frac{\kappa^2}{3}\left(\int M_{p_*}(x)^{1/3}\,dx\right)^3.
$$

![极限分布与两种离散网格](mesh.png)

固定每个有限预算和无限制预算的极限都已确定。由于放宽预算不会使成本上升，取一个充分大的有限预算夹住其后的全部预算，再处理余下有限项，即得余项对状态数的一致性。这种一致性给的是相对于 $d^4$ 的绝对误差，不能保证比 $d^4$ 更小的差值有一致相对精度。

## 7. 两个应用与复核方式

噪声泊松传感器中，若环境翻转率为 $\gamma$，采样率为 $f$，准确率为 $(1+\eta)/2$，令 $\rho=\sqrt{1-\eta^2}$，$f_0=2\gamma/\rho$。由耗散侧趋于匹配点时 $g\to1/\rho$，故

$$
\lim_{f\uparrow f_0}
\frac{\gamma\mu(U-V_\infty)}{(f_0-f)^2}
=\frac{\eta^4\rho^2}{(1+\rho)^2}G_\infty(1/\rho).
$$

扩大隐藏网络不改变最低成本趋零的一阶斜率，二阶节省系数在 $0<\eta<\sqrt3/2$ 时才严格为正。

若给每个微观态附加单位时间成本 $\xi d^4$，先固定 $\xi$ 令 $d\downarrow0$。归一化后的价差极限为 $\min_m\{\Gamma(G_\infty-G_m)+2\xi m\}$。在 $0<g<2$ 时再令 $\xi\downarrow0$，最优每侧节点数 $m\sim(\Gamma K_g/\xi)^{1/3}$，价差极限渐近 $3(\Gamma K_g)^{1/3}\xi^{2/3}$。这是有先后顺序的两个极限。当 $g\ge2$ 时，四阶增益恒为零，含状态费用的极限问题选择四态。

运行 `python verify.py --plot` 需要 Python 3.11 或更高版本、NumPy、SciPy、mpmath 和 Matplotlib。脚本用 80 位十进制精度构造均匀、非对称、三节点最优及九节点实例，检查保证整条观测律所需的矩阵闭合，再核对四阶系数。网格图中的分位节点直接使用 $\delta=0$ 作数值展示。证明中先固定正的正则化参数再取极限，避免对端点奇异密度假定一致收敛。脚本中的数值实例用于检验公式，不承担对任意隐藏网络的最小值证明。
