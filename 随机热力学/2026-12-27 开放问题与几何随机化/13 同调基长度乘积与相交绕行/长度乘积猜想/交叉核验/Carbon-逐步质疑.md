# `bkp.tex`（§3–§7）反方几何拓扑逐跨步质疑与修补引理

本报告以反方几何拓扑审稿人立场，对 [bkp.tex](../bkp.tex) 现版本第 3–7 节的每一处压缩推理做拆解式压力测试。审查原则如下：
1. **禁止笼统放行**：凡原文将多步拓扑、测度或微分几何推理压缩为一句话之处，均剥离出其**最危险的隐含断言**，尝试构造**最小反例**，判定**是否存在真实漏洞或可否修复**，并给出**可直接替换入稿的严谨中间引理与完整证明**。
2. **严查量词、极限与常数**：所有小参数（平移余量、光滑化误差 $\eta$、嵌套分离裕度 $\delta$、核部提升容差与连接弧容差 $\varepsilon$）必须给出无循环依赖的显式先后次序；不允许在固定 $b$ 的不等式中依赖含义模糊的渐近记号 $o(1)$。

---

## 零、最严重发现先行通报（第 284 行真实字面谬误与两处高危压缩）

在进入逐节清单前，先行指出本次逐行拆解抓出的三处最核心问题：

1. **【真实字面错误 · §5 第 284 行】“在同调类中极小化给出单条闭测地线”在黎曼几何中不成立**
   - 原稿第 284 行写：*“Each chosen class is nonzero, so minimizing in its homology class gives a closed geodesic without increasing its length.”*
   - **反例**：取亏格 $g=2$ 的哑铃形闭可定向曲面 $S$，左右两柄各有长 $0.1$ 的非同调腰部简单闭测地线 $\gamma_1,\gamma_2$，中间由长 $100$ 的细长圆柱连接。考虑非零类 $h=[\gamma_1]+[\gamma_2]$（在 $H_1(S;\mathbb F_2)$ 中非零，在 $H_1(S;\mathbb Z)$ 中甚至是本原整基元）。在同调类 $h$ 中极小化 1-链长度（标准同调极小化含义），唯一极小元是**不连通的两分支测地线组** $\gamma_1\sqcup\gamma_2$（总长 $0.2$），而非定理 1 要求的**单条**闭测地线（任何代表 $h$ 的单条连通闭曲线须往返长颈两次，长度 $>200$）。即便强行解释为“在代表 $h$ 的单条闭曲线族中极小化”，同一同调类包含无穷多个自由同伦类，不能直接套用单自由同伦类的紧性而不重走单射半径稳定性论证。
   - **修复机制**：必须利用前文构造出的 $\xi_j,\zeta_j,\beta_i,\Gamma_i$ **本身已是单条连通闭曲线**这一关键几何事实，改为**在其各自所属的非平凡自由同伦类中取长度极小闭曲线**（Cartan 定理），因自由同伦保持任意系数环（含 $\mathbb F_2$ 与 $\mathbb Z$）上的奇异一维同调类。

2. **【高危拓扑跳步 · §6 第 290 行】一般位置浸入微扰未约束共享顶点处的出射切方向，可致无穷多交点**
   - 原稿第 290 行写：*“Perturb to immersed arcs in general position with distinct vertices away from interior crossings... Subdivide its image at all crossings”*。
   - **反例企图**：若两条光滑浸入弧共享同一端点 $v$ 且在 $v$ 处出射切向量相同（相切出射），即便弧内部除交点外无自切，仍可在 $v$ 的邻域内发生如 $y=x^3\sin(1/x)$ 式的阻尼振荡横截相交，产生**无穷多个**趋于 $v$ 的内部横截交点，导致细分后不再是有限多重图，无法代入引理 2。
   - **修复机制**：微扰一般位置条件必须显式加入**“在每个顶点处各关联半边的出射单位切向量两两互异”**，由局部反函数定理在顶点小邻域内排除近端交点，再由弧内紧性保证总交点数有限。

3. **【中危分析跳步 · §3 第 120 行与第 144–148 行】Fubini 定理的联合可测性前提及跨尺度横截性对 $\widehat B_R\le\sum_{S\ge R}B_S$ 的支撑**
   - 第 120 行对不可数多个点 $x\in Y$ 的临界/相切/三重交事件直接用 Fubini，需由 $Y$ 的紧性先证坏参数集在平移与阈值乘积空间中为闭集（Borel 可测）；且第 146 行 $\widehat B_R\le \sum_{S\ge R} B_S$ 依赖**不同尺度** $S'\ne S_0$ 的水平线之间亦两两横截（否则细尺度界面可与粗尺度暴露弧在正长度子弧上重合但法向翻转或分裂，需确认第 120 行对 $i\ne i', j\ne j'$ 亦施加了二元 Sard 定理）。

---

## 一、§3 随机树与带权切口周长（第 96–158 行）

### 跨步 3.1：割迹非光滑距离函数的全局单侧光滑逼近与 Sard–Fubini 量词（第 114–123 行）

- **最危险的隐含断言**
  1. 对曲面上任意点 $p_i$，距离函数 $d_Y(p_i,\cdot)$ 在 $p_i$ 点及割迹 $\operatorname{Cut}(p_i)$ 上不可微，但存在全局 $C^\infty(Y)$ 函数 $f_i^0$ 同时满足一致误差 $<R_J/20$ 与全局梯度上界 $|\nabla f_i^0|\le 3/2$。
  2. 坏参数集 $\mathcal B\subset (-\eta_0,\eta_0)^m\times[1,2]$（存在某尺度水平集含临界点、命中 $F$、非横截双交或存在三重点）是乘积 Lebesgue 可测集，且固定确定性平移后所得的全测度集 $G_t\subset[1,2]$ 对所有 $m!$ 个排列及跨尺度交集同时有效。
- **最小反例企图**
  - *企图 A*：若先取极细磨光半径 $\rho$ 再随 $\rho$ 加密坐标球覆盖，单位分解导数项 $\sum_\alpha |(d_i*\varphi_\rho)-d_i|\,|\nabla\psi_\alpha|$ 中 $\sum_\alpha |\nabla\psi_\alpha|\sim \rho^{-1}$ 会与误差 $O(\rho)$ 相抵，产生 $O(1)$ 乃至失控的梯度增量，突破 $3/2$。
  - *企图 B*：粗尺度 $S_0$ 的水平集 $\{f_1=tS_0\}$ 与细尺度 $R<S_0$ 的水平集 $\{f_2=tR\}$ 若在一段正弧长上相切重合，第 120 行若仅检查了同尺度 $R_j=R_{j'}$ 的横截性，后续第 146 行细化边界分析将失效。
- **能否修复**：**可完全修复**（须固定“先选覆盖与单位分解、后选磨光半径”的量词顺序，并对所有 $i\ne i'$ 及**任意**尺度对 $(R_j,R_{j'})$ 应用二元 Sard 定理）。
- **严谨中间引理与证明**

> **引理 3.1（带平移余量的单侧光滑距离逼近与跨尺度正则阈值集）**
> 设 $(Y,g)$ 为紧光滑无边连通二维黎曼流形，$F\subset Y$ 有限，$p_1,\dots,p_m\in F$ 互异（$m\ge 2$），$R_j=2^{-j}R_0$（$0\le j\le J$）满足 $R_0>2\diam Y$ 及 $10R_J<\min_{i\ne i'}d_Y(p_i,p_{i'})$。则存在确定性的光滑函数族 $f_1,\dots,f_m\in C^\infty(Y)$ 及全测度 Borel 集 $G_t\subset[1,2]$（$\operatorname{Leb}([1,2]\setminus G_t)=0$），使得：
> 1. 对一切 $x\in Y$ 与 $1\le i\le m$，有 $d_Y(p_i,x)<f_i(x)<d_Y(p_i,x)+R_J/10$ 且 $|\nabla_g f_i(x)|_g\le 3/2$；
> 2. 集合 $\{x\in Y : \exists i\ne i',\, f_i(x)=f_{i'}(x)\}$ 在 $Y$ 上面积为零；
> 3. 对任意 $t\in G_t$，所有水平集 $L_{i,j}(t):=\{x\in Y : f_i(x)=tR_j\}$（$1\le i\le m,\,0\le j\le J$）均为避开 $F$ 的光滑一维正则子流形；对任意 $(i,j)\ne(i',j')$，$L_{i,j}(t)$ 与 $L_{i',j'}(t)$ 横截相交（当 $i=i', j\ne j'$ 时无交）；对任意两两互异的三元组 $(i_1,j_1),(i_2,j_2),(i_3,j_3)$，有 $L_{i_1,j_1}(t)\cap L_{i_2,j_2}(t)\cap L_{i_3,j_3}(t)=\emptyset$。
>
> **证明**：取 $\eta=1/4$。由 $Y$ 紧，取有限开覆盖 $\{U_\alpha\}_{\alpha=1}^N$ 及局部微分同胚 $\kappa_\alpha: \widetilde U_\alpha\to B_{\mathbb R^2}(0,2)$（其中 $U_\alpha=\kappa_\alpha^{-1}(B_{\mathbb R^2}(0,1))$），使拉回度量满足 $(1+\eta/4)^{-2}\delta_{\text{eucl}}\le (\kappa_\alpha^{-1})^*g\le (1+\eta/4)^2\delta_{\text{eucl}}$。固定从属于 $\{U_\alpha\}$ 的光滑单位分解 $\{\psi_\alpha\}$，记常数 $M_\psi:=\sup_{x\in Y}\sum_{\alpha=1}^N |\nabla_g\psi_\alpha(x)|_g<\infty$。对每个 $i$，函数 $d_i:=d_Y(p_i,\cdot)$ 在 $(Y,g)$ 上 $1$-Lipschitz，故 $d_i\circ\kappa_\alpha^{-1}$ 在 $B_{\mathbb R^2}(0,2)$ 上 $(1+\eta/4)$-Lipschitz。在欧氏坐标下用标准径向核磨光半径 $\rho\in(0,1/2)$，得 $h_{i,\alpha}^{(\rho)}\in C^\infty(U_\alpha)$，其欧氏梯度 $\le 1+\eta/4$，从而黎曼梯度 $|\nabla_g h_{i,\alpha}^{(\rho)}|_g\le (1+\eta/4)^2$。取 $\rho$ 充分小使 $\sup_{U_\alpha}|h_{i,\alpha}^{(\rho)}-d_i|<\min\bigl(\frac{\eta}{2(M_\psi+1)}, \frac{R_J}{80}\bigr)$，令 $f_i^0:=\frac{R_J}{20}+\sum_{\alpha=1}^N \psi_\alpha h_{i,\alpha}^{(\rho)}\in C^\infty(Y)$。则 $|f_i^0-(d_i+R_J/20)|<R_J/80$，且 $|\nabla_g f_i^0|_g\le (1+\eta/4)^2 + M_\psi\frac{\eta}{2(M_\psi+1)} < 1+\eta < 3/2$。
>
> 设 $\eta_0:=R_J/40$，对 $s=(s_1,\dots,s_m)\in[-\eta_0,\eta_0]^m$ 令 $f_i^{(s)}:=f_i^0+s_i$，则无论 $s$ 如何取值均严格满足性质 (1)。在紧空间 $\mathcal P:=[-\eta_0,\eta_0]^m\times[1,2]$ 中定义坏集 $\mathcal B$ 为以下有限个集合之并：
> - $\mathcal B_1(i,j)=\{(s,t)\in\mathcal P : \exists x\in Y,\, f_i^0(x)+s_i=tR_j \text{ 且 } \dd f_i^0(x)=0\}$；
> - $\mathcal B_2(i,j,p)=\{(s,t)\in\mathcal P : f_i^0(p)+s_i=tR_j\}$（$p\in F$）；
> - $\mathcal B_3(i,j;i',j')=\{(s,t)\in\mathcal P : \exists x\in Y,\, f_i^0(x)+s_i=tR_j,\, f_{i'}^0(x)+s_{i'}=tR_{j'},\, \dd f_i^0(x)\wedge\dd f_{i'}^0(x)=0\}$（$i\ne i'$）；
> - $\mathcal B_4(i_1,j_1;i_2,j_2;i_3,j_3)=\{(s,t)\in\mathcal P : \exists x\in Y,\,\forall r\in\{1,2,3\},\, f_{i_r}^0(x)+s_{i_r}=tR_{j_r}\}$（$m\ge 3$ 且 $i_1,i_2,i_3$ 互异）。
>
> 因每个集合均为紧空间 $\mathcal P\times Y$（或 $\mathcal P$）中闭集在 $\mathcal P$ 上的投影，故均为紧集（从而 Borel 可测）。对任意固定的 $t\in[1,2]$：由一元 Sard 定理知 $f_i^0$ 临界值集在 $\mathbb R$ 中零测，故 $\mathcal B_1(i,j)_t$ 在 $[-\eta_0,\eta_0]^m$ 中零测；$\mathcal B_2(i,j,p)_t$ 为超平面故零测；对 $i\ne i'$，二元光滑映射 $(f_i^0,f_{i'}^0):Y\to\mathbb R^2$ 的临界值集由 Sard 定理在 $\mathbb R^2$ 中二维零测，而 $(s_i,s_{i'})\mapsto (tR_j-s_i,tR_{j'}-s_{i'})$ 为平移微分同胚，故 $\mathcal B_3(i,j;i',j')_t$ 零测；当 $m\ge 3$ 且 $i_1,i_2,i_3$ 互异时，二维紧流形 $Y$ 到 $\mathbb R^3$ 的光滑映射像集具有三维 Lebesgue 测度零（光滑流形到高维空间的光滑映射像零测，Sard 定理特例），故 $\mathcal B_4(\cdots)_t$ 零测。由 Fubini 定理，$\mathcal B$ 在 $\mathcal P$ 中测度为零，从而对几乎处处 $s\in(-\eta_0,\eta_0)^m$，切片 $\mathcal B_s\subset[1,2]$ 一维测度为零。同理，集 $\{(s,x)\in[-\eta_0,\eta_0]^m\times Y : \exists i\ne i',\, f_i^0(x)+s_i=f_{i'}^0(x)+s_{i'}\}$ 对每个固定 $x$ 的 $s$-切片为有限超平面并（零测），由 Fubini 知对几乎处处 $s$ 其 $x$-切片面积为零。取定一个同时满足两者的 $s^*\in(-\eta_0,\eta_0)^m$，令 $f_i:=f_i^{(s^*)}$，$G_t:=[1,2]\setminus \mathcal B_{s^*}$。最后，若三个互异对 $(i_r,j_r)$ 中有两个标号相同（含 $m=2$ 的一切三元组），设 $i_1=i_2$ 且 $j_1\ne j_2$，因 $t\ge 1>0$ 故 $tR_{j_1}\ne tR_{j_2}$，有 $L_{i_1,j_1}(t)\cap L_{i_1,j_2}(t)=\emptyset$，三重点自动为空。证毕。

---

### 跨步 3.2：奇异权共面积双计、跨尺度细化周长与树叶双射性（第 126–150 行）

- **最危险的隐含断言**
  1. 在开胞腔划分 $V_{\pi(k),R}=\{f_{\pi(k)}<tR\}\cap\bigcap_{l<k}\{f_{\pi(l)}>tR\}$ 与无覆盖胞腔 $V_{\infty,R}=\bigcap_i\{f_i>tR\}$ 下，暴露弧恰好只属于**两个**开胞腔的拓扑边界（尽管在交点处有三个或四个胞腔汇合，且细化后同一粗尺度暴露弧两侧可能各有多个细尺度子胞腔）。
  2. 以“含终端的细化胞腔（保留不同尺度层级）”为节点构造的树 $T$，其全部叶子**恰好**位于最细层 $R_J$ 且与 $m$ 个终端一一对应（中间层不会产生无子节点的悬挂叶）。
- **最小反例企图**
  - *企图*：设某终端 $p_a$ 在某尺度 $R_j$ 恰好落入边界 $\bigcup_i \{f_i=tR_j\}$ 上，或落入“无覆盖胞腔” $V_{\infty, R_j}$。若 $p_a$ 落入边界，则由于开胞腔丢弃了界面（“ignore interfaces when defining the partition”），$p_a$ 在尺度 $R_j$ 将不属于任何开胞腔，导致其在树 $T$ 中的祖先链在 $R_{j-1}$ 处断裂并产生中间层假叶！又若 $p_a,p_b$ 同落入 $V_{\infty, R_J}$，由于 $V_{\infty, R_J}$ 的直径不受 $4R_J$ 控制，两终端在最细层仍未分离！
- **能否修复**：**完全成立，但须显式写出排除上述两类退化的不等式链**：(i) 对 $t\in G_t$，所有界面避开 $F\supset\{p_1,\dots,p_m\}$，故终端绝不落入界面；(ii) 由 $f_a(p_a)<d_Y(p_a,p_a)+R_J/10=R_J/10<1\cdot R_J\le tR_j$，每个终端 $p_a$ 在**一切尺度**下均满足 $\min_i f_i(p_a)<tR_j$，故绝不落入无覆盖胞腔 $V_{\infty, R_j}$，必落入某个直径 $\le 4R_j$ 的具标号开胞腔！
- **严谨中间引理与证明**

> **引理 3.2（细化界面双计守恒与终端树结构）**
> 在引理 3.1 固定的 $f_1,\dots,f_m$ 下，对任意 $\pi\in S_m$ 与任意 $t\in G_t$：
> 1. 对每个尺度 $R=R_j$，记 $B_R(\pi,t):=\sum_{c\in\{1,\dots,m,\infty\}} |\partial V_{c,R}|_w$，记细化开胞腔族 $\{U_{\mathbf c,R}\}$（其中 $\mathbf c=(c_S)_{S\ge R}$ 遍历使 $\bigcap_{S\ge R} V_{c_S,S}\ne\emptyset$ 的标号历史）的总加权周长为 $\widehat B_R(\pi,t):=\sum_{\mathbf c}|\partial U_{\mathbf c,R}|_w$。则逐样本成立 $\widehat B_R(\pi,t)\le \sum_{S\ge R} B_S(\pi,t)$，且对 $(\pi,t)\sim\mathrm{Unif}(S_m\times[1,2])$ 有 $\sum_{j=0}^J R_j \mathbb E[B_{R_j}]\le 3H_m W$。
> 2. 每个终端 $p_a$（$1\le a\le m$）在每个尺度 $R_j$（$0\le j\le J$）均属于唯一的具标号细化开胞腔 $U^{(a)}_{R_j}$（即 $c_{R_l}\in\{1,\dots,m\}$ 对一切 $l\le j$ 成立）。在 $j=0$ 时 $U^{(1)}_{R_0}=\dots=U^{(m)}_{R_0}=Y$；在 $j=J$ 时 $U^{(1)}_{R_J},\dots,U^{(m)}_{R_J}$ 两两互异。故按父子包含关系连边（边长 $4R_j$）所得有根树 $T$ 的叶子恰为第 $J$ 层的 $m$ 个终端节点，且满足 $d_T(p_a,p_b)\ge d_Y(p_a,p_b)$。
>
> **证明**：(1) 固定 $t\in G_t$ 与 $\pi\in S_m$。记有限交点集 $\mathcal X(t):=\bigcup_{(i,j)\ne(i',j')}(L_{i,j}(t)\cap L_{i',j'}(t))$。因紧流形上横截一维闭子流形两两交点有限，$\mathcal X(t)$ 为有限集，一维弧长测度为零。对任意尺度 $S$，开集族 $\{V_{c,S}\}_c$ 两两无交且并集稠密于 $Y$（补集为 $\bigcup_i L_{i,S}(t)$）。取 $x\in L_{i,S}(t)\setminus \mathcal X(t)$，设 $i=\pi(k)$。在 $x$ 处其余 $f_{i'}(x)\ne tS$（$i'\ne i$）：若存在 $l<k$ 使 $f_{\pi(l)}(x)<tS$，取最小此种 $l_0$，则 $x$ 的某开邻域完全落入 $V_{\pi(l_0),S}$，故 $x\notin \bigcup_c \partial V_{c,S}$；反之若对一切 $l<k$ 有 $f_{\pi(l)}(x)>tS$（当 $x$ 无并列值 $f_{i'}(x)=f_i(x)$ 时，等价于在 $\{i\}\cup\{i':f_{i'}(x)<f_i(x)\}$ 共 $r_i(x)$ 个标号中 $\pi$ 将 $i$ 排在首位），则 $L_{i,S}(t)$ 在 $x$ 的小邻域内将两侧精确分为 $V_{i,S}$ 与唯一的后继胞腔 $V_{c',S}$，故 $x$ 恰属于两个胞腔边界。进一步在尺度 $R\le S$ 细化时，因 $x\notin\mathcal X(t)$，对一切 $S'\in[R,S]\setminus\{S\}$ 均有 $x\notin \bigcup_{i'} L_{i',S'}(t)$，故 $x$ 属于唯一的开胞腔 $V_{c_{S'},S'}$；从而在 $x$ 的小邻域内，细化胞腔仅由 $S$ 层的 $V_{i,S}$ 与 $V_{c',S}$ 与同一开邻域 $\bigcap_{S'\ne S}V_{c_{S'},S'}$ 相交所得的两个细化胞腔拼成。因此任意点 $x\in \bigl(\bigcup_{S\ge R}\bigcup_i L_{i,S}(t)\bigr)\setminus\mathcal X(t)$ 在 $\widehat B_R$ 中的重数（$0$ 或 $2$）等于其在某唯一尺度 $S\ge R$ 的 $B_S$ 中的重数，积分即得 $\widehat B_R\le\sum_{S\ge R}B_S$。对截断有界连续权 $w_N=\min(w,N)$，先对 $\pi$ 求均值（无并列点集在每条 $L_{i,R}(t)$ 上占满全弧长，因同尺度并列点即 $L_{i,R}(t)\cap L_{i',R}(t)\subset\mathcal X(t)$ 有限），再对 $t\in[1,2]$ 作变量替换 $\tau=tR\in[R,2R]$ 并用光滑函数 $f_i$ 的黎曼余面积公式，由 $|\nabla_g f_i|_g\le 3/2$、二进半开区间 $[R_j,2R_j)$ 互不相交及几乎处处 $x$ 处 $\{r_1(x),\dots,r_m(x)\}=\{1,\dots,m\}$，得 $\sum_{j=0}^J R_j\mathbb E[B_{R_j,w_N}]\le 3H_m\int_Y w_N\,\dd A\le 3H_m W$；令 $N\to\infty$ 由单调收敛定理得证。
>
> (2) 由 $t\in G_t$ 知 $F\cap \bigcup_{i,j} L_{i,j}(t)=\emptyset$，且 $f_a(p_a)<R_J/10<tR_j$，故 $p_a$ 必获具标号开胞腔 $c_{R_j}\in\{1,\dots,m\}$。在 $j=0$ 时，对一切 $x\in Y$ 与一切 $i$ 有 $f_i(x)<\diam Y+R_J/10<2\diam Y<R_0\le tR_0$，故 $V_{\pi(1),R_0}=Y$，所有终端共享单节点 $Y$。对任意 $c\in\{1,\dots,m\}$，若 $x,y\in V_{c,R}$，则 $d_Y(p_c,x)<f_c(x)<tR\le 2R$ 且 $d_Y(p_c,y)<2R$，故 $\diam(V_{c,R})<4R$；在 $R=R_J$ 时 $4R_J<10R_J<\min_{a\ne b}d_Y(p_a,p_b)$，故 $m$ 个终端的细化胞腔两两无交。因第 $j<J$ 层任一含终端 $p_a$ 的节点在第 $j+1$ 层必有包含 $p_a$ 的子节点，树 $T$ 无中间层叶子。若 $p_a\ne p_b$ 首次在 $R_j$（必有 $j\ge 1$）分裂，则二者在 $R_{j-1}=2R_j$ 共处同一具标号胞腔，故 $d_Y(p_a,p_b)<4(2R_j)=8R_j$，而树路径至少含第 $j$ 层两条长 $4R_j$ 的边，故 $d_T(p_a,p_b)\ge 8R_j>d_Y(p_a,p_b)$。证毕。

---

### 跨步 3.3：深度裕度平移 $\phi>j\delta$ 下的角点稳定性、极小二边形坍缩与周长收敛（第 151–158 行）

- **最危险的隐含断言**
  将深度 $j\ge 1$ 节点的全部不等式 $\phi_\alpha>0$（$\alpha\in\mathcal A_u$）统一收紧为 $\phi_\alpha>j\delta$ 后，对充分小的 $\delta>0$，新开集 $U_u(\delta)$ 的闭包 $K_u(\delta)=\overline{U_u(\delta)}$ 仍是带角嵌入紧子曲面，满足 $\operatorname{int}(K_u(\delta))=U_u(\delta)$（不会因两条弧退缩相切产生孤立点、一维须边或对顶双象限角点），且 $|\partial U_u(\delta)|_w\to |\partial U_u(0)|_w$。
- **最小反例企图**
  - *企图*：设在 $\delta=0$ 时，某节点 $U_u(0)$ 含有一个极窄的凸透镜形连通分支 $\{\phi_1>0,\phi_2>0\}$，宽度为 $\varepsilon_0$。当 $\delta$ 取正值且 $j\delta > \varepsilon_0/2$ 时，两条移动边界越过彼此，在其临界相切瞬间 $\phi_1=j\delta$ 与 $\phi_2=j\delta$ **不再横截**，闭包退化出孤立点！
- **能否修复**：**可修复，关键在于量词次序**：样本 $(\pi,t)$（且 $t\in G_t$）在取 $\delta\downarrow 0$ **之前已经固定**！因此有限组光滑函数 $\{\phi_\alpha\}$ 之间的最小临界梯度、最小双交横截行列式、最小三函数零点偏离量以及 $F$ 到零水平集的距离均为**严格正的确定性常数**；只需取 $(J+1)\delta$ 严格小于这些正常数，临界相切瞬间根本不会在 $(0,\delta_*]$ 内发生！
- **严谨中间引理与证明**

> **引理 3.3（固定正则划分的深度裕度内缩与周长连续性）**
> 设 $Y$ 为紧光滑曲面，$F\subset Y$ 有限，$w\in C^0(Y\setminus F,(0,\infty))$。设 $\Phi$ 为 $C^\infty(Y)$ 中有限个函数构成的集合，满足：(a) 对每个 $\phi\in\Phi$，$0$ 是 $\phi$ 的正则值且 $\phi^{-1}(0)\cap F=\emptyset$；(b) 对任意 $\phi_1,\phi_2\in\Phi$，若 $\phi_1^{-1}(0)\cap\phi_2^{-1}(0)\ne\emptyset$ 且 $\phi_1\ne\phi_2$，则二者横截相交（特别地 $\phi_2\ne -\phi_1$ 在交点处不发生）；(c) $\Phi$ 中任意三个互异函数的零水平集交集为空。则存在 $\delta_*>0$，使得对任意子集 $\mathcal A\subset\Phi$ 及任意 $c\in[0,\delta_*]$，开集 $U_{\mathcal A}(c):=\bigcap_{\phi\in\mathcal A}\{\phi>c\}$ 满足：
> 1. $U_{\mathcal A}(c)\cap F = U_{\mathcal A}(0)\cap F$，且 $\partial U_{\mathcal A}(c)\cap F=\emptyset$；
> 2. $K_{\mathcal A}(c):=\overline{U_{\mathcal A}(c)}$ 是拓扑二维紧流形（允许空集或全曲面 $Y$），$\operatorname{int}(K_{\mathcal A}(c))=U_{\mathcal A}(c)$，且 $\partial U_{\mathcal A}(c)=\partial K_{\mathcal A}(c)$ 为有限条互不相交的分段光滑简单闭曲线之并；
> 3. $\lim_{c\downarrow 0}|\partial U_{\mathcal A}(c)|_w = |\partial U_{\mathcal A}(0)|_w$。
>
> **证明**：由 $Y$ 紧及 $\Phi, F$ 有限，存在 $\delta_1>0$ 使：(i) $\min_{p\in F,\phi\in\Phi}|\phi(p)|>\delta_1$；(ii) 在紧集 $\{|\phi|\le\delta_1\}$ 上 $|\nabla_g\phi|_g\ge c_0>0$（若 $\phi^{-1}(0)=\emptyset$，则 $\phi$ 在连通 $Y$ 上恒正或恒负，取 $\delta_1<\min_Y|\phi|$ 使 $\{\phi=c\}=\emptyset$）；(iii) 对任意 $\phi_1\ne\phi_2$（且 $\phi_1\ne -\phi_2$），在紧集 $\{|\phi_1|\le\delta_1,|\phi_2|\le\delta_1\}$ 上 $|\dd\phi_1\wedge\dd\phi_2|_g\ge c_1>0$（若 $\phi_1^{-1}(0)\cap\phi_2^{-1}(0)=\emptyset$ 则紧集距离为正，取 $\delta_1$ 使 $\{|\phi_1|\le\delta_1\}\cap\{|\phi_2|\le\delta_1\}=\emptyset$；若 $\phi_2=-\phi_1$，对 $c>0$ 有 $\{\phi_1>c\}\cap\{-\phi_1>c\}=\emptyset$，而 $c=0$ 时本不属于同一非空开胞腔）；(iv) 对任意互异 $\phi_1,\phi_2,\phi_3\in\Phi$，$\max(|\phi_1|,|\phi_2|,|\phi_3|)>\delta_1$ 在 $Y$ 上恒成立。
>
> 对一切 $c\in[0,\delta_1]$，性质 (1) 由 (i) 立得。对任意 $x\in \overline{\bigcap_{\phi\in\mathcal A}\{\phi>c\}}\setminus U_{\mathcal A}(c)$，活跃约束集 $\mathcal A_x:=\{\phi\in\mathcal A : \phi(x)=c\}$ 由 (iv) 知基数 $|\mathcal A_x|\in\{1,2\}$（其余 $\phi\in\mathcal A\setminus\mathcal A_x$ 满足 $\phi(x)>c$）。若 $\mathcal A_x=\{\phi_1\}$，由 (ii) 可取局部光滑坐标 $(u_1,u_2)$ 使 $u_1=\phi_1-c$，在该坐标邻域内 $U_{\mathcal A}(c)=\{u_1>0\}$，$\overline{U_{\mathcal A}(c)}=\{u_1\ge 0\}$；若 $\mathcal A_x=\{\phi_1,\phi_2\}$，由 (iii) 知 $(u_1,u_2)=(\phi_1-c,\phi_2-c)$ 为 $x$ 附近的局部微分同胚坐标，在该坐标邻域内 $U_{\mathcal A}(c)=\{u_1>0,u_2>0\}$（**单一开第一象限**），其闭包恰为闭第一象限 $\{u_1\ge 0,u_2\ge 0\}$，内部恰为 $\{u_1>0,u_2>0\}$，边界为折线 $\{u_1=0,u_2\ge 0\}\cup\{u_2=0,u_1\ge 0\}$（经极坐标倍角同胚于闭上半平面边界）。因此 $\overline{U_{\mathcal A}(c)}=K_{\mathcal A}(c)$ 处处局部同胚于二维闭半平面且 $\operatorname{int}(K_{\mathcal A}(c))=U_{\mathcal A}(c)$；其边界为紧一维拓扑流形，且由有限条光滑闭曲线上的有限横截交点分割为有限段光滑正则弧，故为有限条互不相交的分段光滑简单闭曲线。
>
> 最后证 (3)：对每个 $\phi\in\mathcal A$，沿归一化梯度流将光滑水平集 $\phi^{-1}(0)$ 微分同胚映至 $\phi^{-1}(c)$（记为 $\Psi_{\phi,c}:\phi^{-1}(0)\to\phi^{-1}(c)$，$c\in[0,\delta_2]$，$\delta_2\le\delta_1$），使 $\bigcup_{c\in[0,\delta_2]}\phi^{-1}(c)$ 与 $F$ 保持正距离（故 $w$ 在其上一致有界连续），且弧长雅可比 $J_{\phi,c}\to 1$ 一致收敛。边界周长可分解为 $|\partial U_{\mathcal A}(c)|_w = \sum_{\phi\in\mathcal A}\int_{\phi^{-1}(0)} \bigl(\prod_{\psi\in\mathcal A\setminus\{\phi\}}\mathbf 1_{\psi(\Psi_{\phi,c}(y))>c}\bigr)\, w(\Psi_{\phi,c}(y)) J_{\phi,c}(y)\,\dd s(y)$。对任意 $y\in\phi^{-1}(0)\setminus\bigcup_{\psi\ne\phi}\psi^{-1}(0)$（补集在 $\phi^{-1}(0)$ 中仅为有限个横截交点，一维测度为零），有 $\psi(y)\ne 0$，故当 $c\downarrow 0$ 时 $\mathbf 1_{\psi(\Psi_{\phi,c}(y))>c}\to \mathbf 1_{\psi(y)>0}$ 逐点成立。由控制收敛定理得极限等于 $|\partial U_{\mathcal A}(0)|_w$。对树 $T$ 的深度 $j\in\{1,\dots,J+1\}$ 取 $(J+1)\delta\le\delta_2$ 并使总误差 $<H_m W$，即得原稿第 155–158 行的全部断言。证毕。

---

## 二、§4 核心曲面离散化与不可定向切开封帽（第 160–208 行）

### 跨步 4.1：不可定向曲面的水平圈面积界与奇异商空间极大无关边集（第 161–184 行）

- **最危险的隐含断言**
  1. 第 179 行：不可定向曲面 $Y$ 上最短和模二基元 $\gamma$ 被任意长度 $<1$ 的正则水平集横截切割时，每个水平分支与 $\gamma$ 的交点数必为偶数（即便 $[\gamma]\cdot[\gamma]=1\pmod 2$）。
  2. 第 183 行（现版本新增句）：*“Equivalently, retain a maximal independent family of edges modulo singular boundaries. Independence gives injectivity on cycles, and spanning still gives surjectivity.”* 这一拟阵式删边直接跨越了“商空间线性组合不自动保持图边界为零”的潜在障碍！
- **最小反例企图**
  - *针对第 183 行的反例企图*：设原图 $G_0$ 中有两条边 $e_1,e_2$ 的终点在抽象图上不同（$v_1\ne v_2$），但在曲面 $Y$ 上被映到了**同一个点** $f(v_1)=f(v_2)\in Y$！此时 $e_1-e_2$ 在 $C_1(Y;\mathbb F_2)/B_1(Y;\mathbb F_2)$ 中可能构成奇异闭链甚至奇异边缘（从而 $e_2$ 被当作“模奇异边缘相关”而删去），但在抽象图 $G_0$ 中 $\partial^{G_0} e_1\ne \partial^{G_0} e_2$，删去 $e_2$ 后原本经过 $e_2$ 的图圈无法在剩余子图 $G'$ 中闭合成图圈！
- **能否修复**：**能修复，但恰好暴露了一个必须指明的隐藏前提**——第 181 行取的是互距 $\ge 1/4>0$ 的极大分离点集 $V\subset Y$，故**图顶点到 $Y$ 的映射 $V\hookrightarrow Y$ 是严格单射**！一旦顶点映射单射，零维链映射 $C_0(G_0;\mathbb F_2)\hookrightarrow C_0^{\text{sing}}(Y;\mathbb F_2)$ 单射，上述反例才被彻底封死！若顶点映射非单射，第 183 行的“Equivalently...”命题真的会假！
- **严谨中间引理与证明**

> **引理 4.1（顶点单射下的模奇异边缘极大无关子图同构）**
> 设有限多重图 $G_0=(V,E)$ 的顶点集 $V\subset Y$ 为 $Y$ 中两两互异的有限点集，每条边 $e\in E$ 赋予连接其两端点的连续路径 $\tau_e:[0,1]\to Y$，使导出映射 $\Phi_*: H_1(G_0;\mathbb F_2)\to H_1^{\text{sing}}(Y;\mathbb F_2)$ 满射，其中 $q=\dim_{\mathbb F_2} H_1^{\text{sing}}(Y;\mathbb F_2)\ge 1$。在商空间 $Q:=C_1^{\text{sing}}(Y;\mathbb F_2)/B_1^{\text{sing}}(Y;\mathbb F_2)$ 中取边集 $E$ 的一个使族 $\{[\tau_e]_Q : e\in E'\}$ 线性无关的极大子集 $E'\subset E$，令 $G':=(V,E')$。则：
> 1. 限制映射 $\Phi_*|_{G'}: H_1(G';\mathbb F_2)\to H_1^{\text{sing}}(Y;\mathbb F_2)$ 是线性同构；
> 2. $|E'|\le |V|-1+q$（特别地当 $|V|\le 32B$ 且每边长 $<1/2$ 时，$\sum_{e\in E'}d_e < (32B+q)/2$）。
>
> **证明**：记链映射 $\Phi: C_1(G_0;\mathbb F_2)\to Q$，$\Phi(e)=[\tau_e]_Q$。因 $B_1^{\text{sing}}(Y;\mathbb F_2)\subset \ker\partial_1^Y$，奇异边缘算子诱导良定义映射 $\bar\partial_1^Y: Q\to C_0^{\text{sing}}(Y;\mathbb F_2)$，满足 $\ker\bar\partial_1^Y = H_1^{\text{sing}}(Y;\mathbb F_2)$，且与图边缘算子交换：$\iota_0\circ\partial_1^{G_0} = \bar\partial_1^Y\circ\Phi$，其中 $\iota_0: C_0(G_0;\mathbb F_2)\to C_0^{\text{sing}}(Y;\mathbb F_2)$ 由顶点互异假定为**单射**。
>
> 由 $E'$ 的线性无关性，$\Phi|_{C_1(G';\mathbb F_2)}: C_1(G';\mathbb F_2)\to Q$ 单射，限制到子空间 $H_1(G';\mathbb F_2)=\ker\partial_1^{G'}$ 上仍单射。任取 $h\in H_1^{\text{sing}}(Y;\mathbb F_2)$，由 $\Phi_*$ 满射存在 $z\in \ker\partial_1^{G_0}$ 使 $\Phi(z)=h$。由 $E'$ 的极大性，$\Phi(z)\in \Phi(C_1(G';\mathbb F_2))$，故存在 $c'\in C_1(G';\mathbb F_2)$ 使 $\Phi(c')=\Phi(z)=h$。作用 $\bar\partial_1^Y$ 得 $\iota_0(\partial_1^{G'}c')=\bar\partial_1^Y(\Phi(c'))=\bar\partial_1^Y(h)=0$；**由 $\iota_0$ 单射**立得 $\partial_1^{G'}c'=0$，即 $c'\in H_1(G';\mathbb F_2)$ 且 $\Phi_*(c')=h$。故 $\Phi_*|_{G'}$ 为同构，$\dim_{\mathbb F_2}H_1(G';\mathbb F_2)=q$。设 $G'$ 有 $c(G')\ge 1$ 个连通分支（因 $q\ge 1\implies |E'|\ge 1\implies |V|\ge 1$），则 $|E'|=\dim_{\mathbb F_2}H_1(G';\mathbb F_2)+|V|-c(G')=q+|V|-c(G')\le |V|-1+q$。证毕。

*(注：第 173–180 行不可定向曲面球面积界 `eq:ball` 中，模二短程线 $\operatorname{sys} H_1(Y;\mathbb F_2)\ge 2\operatorname{inj}(Y)>0$ 保证了最短和基存在及单射半径内自由同伦稳定性；任意闭曲面上 $\mathbb F_2$ 系数 Poincaré 对偶给出横截交点数模二同调不变性，故长 $<1$ 的零同调水平分支必与 $\gamma$ 交偶数次，推导无漏洞。)*

---

### 跨步 4.2：不可定向割缝切开封帽的光滑领口与可求长短圈双重点消解（第 188–201 行）

- **最危险的隐含断言**
  1. 第 196 行：非测地线割缝（有非零测地曲率 $\kappa(s)$）切开后与圆半球赤道按弧长粘合，赋予签号法领坐标 $(s,r)$ 为 $C^\infty$ 坐标卡后，$g_0$ 连续且存在 $C^\infty$ 度量 $g$ 满足 $g_0\le g\le\frac{21}{20}g_0$。
  2. 第 200 行：任意满足 $[\gamma]_Y\ne 0$ 且 $\ell_g(\gamma)<1$ 的**连续可求长闭曲线**（未必分段光滑！），可经不越出同调类且保持 $g_0$-长度 $<1$ 的操作推入 $\operatorname{int} N$，并在（可能不可定向的）$\operatorname{int} N$ 内消解自交点化为互不相交光滑简单闭曲线族。
- **最小反例企图**
  - *企图 A*：若 $\gamma$ 是处处不可微的分形/折线可求长闭曲线，直接对 $\gamma$ 谈“与赤道横截”无意义；若逼近方式不当使长度增加过多，则可能突破 $<1$ 的严格上界。
  - *企图 B*：在不可定向的 $\operatorname{int} N$（如含未切开的长 Möbius 带）中消解自交双重点 `X` 时，两种平滑解开方式 `)(` 与 `=` 中有一种可能生成单侧圈或改变回路连通分支数；是否无论选哪一种解开方式都既不增加长度又保持 $\mathbb F_2$ 同调和？
- **能否修复**：**均可修复**。(A) 利用 $\eta:=1-\ell_g(\gamma)>0$ 的严格余量，先按单射半径细分用测地弦替换为分段测地闭曲线（长度**不增**且自由同伦！），再做 $< \eta/4$ 的光滑横截微扰；(B) 双重点消解完全在围绕交点的**欧氏坐标小圆盘** $D_\rho\subset\operatorname{int} N$ 内进行（圆盘恒可定向！），将圆盘内两条相交直径弦替换为同端点的两条不相交测地弦，由三角不等式长度严格不增，且二者之差在可缩圆盘 $D_\rho$ 内为零维边界的填充，故在 $\mathbb F_2$ 奇异链下同调类严格不变！
- **严谨中间引理与证明**

> **引理 4.2（封帽曲面模二同调短程线保持引理）**
> 设 $S, N, Y, g_0, g$ 如原稿第 188–197 行构造，且 $q=\dim_{\mathbb F_2}H_1(Y;\mathbb F_2)>0$。则对任意满足 $[\gamma]_Y\ne 0\in H_1(Y;\mathbb F_2)$ 的连续闭曲线 $\gamma:S^1\to Y$，必有 $\ell_g(\gamma)\ge 1$。
>
> **证明**：反设存在连续闭曲线 $\gamma$ 使 $[\gamma]_Y\ne 0$ 且 $\ell_g(\gamma)=1-\eta<1$（$\eta>0$）。取精细剖分 $0=t_0<t_1<\dots<t_M=1$ 使每段弧长 $\ell_g(\gamma|_{[t_m,t_{m+1}]})<\operatorname{inj}(Y,g)$，用 $(Y,g)$ 中唯一极小测地段连接相邻分点，得自由同伦于 $\gamma$ 的分段光滑闭曲线 $\gamma_1$，满足 $\ell_{g_0}(\gamma_1)\le \ell_g(\gamma_1)\le 1-\eta$。圆化角点并作 $C^1$-小微扰（保持在 $\operatorname{inj}(Y,g)$ 内），得光滑闭曲线 $\gamma_2$ 横截于光滑一维子流形 $\partial N\subset Y$，且 $\ell_{g_0}(\gamma_2)<1-3\eta/4$，$[\gamma_2]_Y=[\gamma]_Y\ne 0$。因每个半球帽可缩，$\gamma_2$ 不可能全含于某帽内；若 $\gamma_2\cap\partial N\ne\emptyset$，$\gamma_2$ 在帽内的有限段游程各连接赤道上两点 $x_r,y_r$。因圆半球面以赤道为全测地大圆，半球上连接赤道两点的任意路径长度不小于较短赤道弧长，将每段帽内游程替换为较短赤道弧（在可缩帽内相对端点同伦），得分段光滑闭曲线 $\gamma_3\subset N$，满足 $[\gamma_3]_Y=[\gamma]_Y$ 且 $\ell_{g_0}(\gamma_3)\le\ell_{g_0}(\gamma_2)<1-3\eta/4$。沿 $N$ 的向内法领 $(s,r)\mapsto (s,r+\delta_0)$（$\delta_0>0$ 充分小）推入 $\operatorname{int} N$，再圆化角点并作一般位置光滑浸入微扰，得光滑浸入闭曲线 $\gamma_4:S^1\to\operatorname{int} N$，仅含有限个（设为 $K$ 个）横截二重自交点、无三重点，满足 $[\gamma_4]_Y=[\gamma]_Y$ 且 $\ell_S(\gamma_4)<1-\eta/2$。
>
> 对 $K$ 归纳消解双重点：在每个横截双重点 $p$ 处，取 $\operatorname{int} N$ 内互不相交的极小测地凸圆盘 $D_p=B_S(p,\rho)$（$\rho<\eta/(8K+8)$），使 $\gamma_4\cap D_p$ 恰由两条横截穿过 $p$ 的光滑弧组成，在 $\partial D_p$ 上按圆周序交于四点 $z_1,z_2,z_3,z_4$（原弧连接 $z_1\leftrightarrow z_3$ 与 $z_2\leftrightarrow z_4$）。在可缩圆盘 $D_p$ 内改用两条极小测地弦连接 $z_1\leftrightarrow z_2$ 与 $z_3\leftrightarrow z_4$（并在 $\partial D_p$ 附近做总长增量 $<\eta/(4K+4)$ 的光滑圆化）：因 $D_p$ 为测地凸小圆盘，两不相交弦长之和严格小于两相交对角弧长之和（或至多相差 $4\rho$），且新旧一维链之差支集含于可缩圆盘 $D_p\subset\operatorname{int} N$ 内，故为 $D_p$ 内模二奇异边缘！消去全部 $K$ 个双重点后，得到 $\operatorname{int} N$ 内有限条互不相交的光滑简单闭曲线 $c_1,\dots,c_r$，总长 $\sum_{m=1}^r\ell_S(c_m)<1$，且在 $H_1(N;\mathbb F_2)$ 中 $\sum_{m=1}^r[c_m]_N=[\gamma_4]_N$。因 $[\gamma_4]_Y\ne 0$，由第 198 行的 Poincaré 对偶判据知其重粘像 $\sum_{m=1}^r[q(c_m)]_S$ 不属于原割缝张成的子空间，故至少存在一条 $q(c_m)\subset S\setminus(\bigcup\alpha_i\cup\bigcup\zeta_j)$ 满足 $\ell_S(q(c_m))<1$ 且与原割缝族线性无关，与原割缝族基数极大性矛盾。证毕。

---

## 三、§5 非简单投影交数、容差量词与第 284 行同调极小化漏洞（第 209–285 行）

### 跨步 5.1：赤道接触集上的 Lipschitz 投影弧长与非简单重叠边界的同调对偶（第 210–228 行）

- **最危险的隐含断言**
  1. 第 214 行：分段光滑闭曲线 $C\subset Y\setminus F$ 经子午收缩 $\pi_N$ 后，虽可在赤道 $\{r=0\}$ 上发生无穷次相切振荡（退化为仅 Lipschitz 而非分段光滑），其投影变分弧长仍受 $\int_C w\,\dd s_g$ 控制。
  2. 第 222–228 行：投影重粘后的 $D_e$ 在 $S$ 上**极度非简单**（帽内弧全部坍缩并沿割缝往返折叠重叠），且可能包裹了若干单侧割缝帽极点，但式 `(10)`（`eq:dual`）在任意不可定向曲面上依然精确成立。
- **最小反例企图**
  - *企图*：设 $\partial U_e$ 穿过单侧割缝 $\zeta_1$ 的半球帽（但不包含其极点 $p_1^{\text{one}}$），比如一条分支 $C_1$ 跨过北半球左半侧、另一分支 $C_2$ 跨过右半侧；投影后 $q(\pi_N(C_1))$ 与 $q(\pi_N(C_2))$ 各自在 $S$ 上绕单侧圈 $\zeta_1$ **恰好一圈**（均带非零 $[\zeta_1]$ 分量！），是否会污染式 `(10)` 右端仅含双侧割缝 $[\alpha_i]$ 的表达式？
- **能否修复**：**单个分支确实可带 $[\zeta_j]$ 分量（原稿第 228 行已敏锐声明“even if individual components have other homology”），但整个边界总和 $[D_e]$ 中两侧必成对抵消**！因为 $K_e'$ 作为紧二维带边拓扑流形，其模二基本二维奇异链 $\Sigma\in C_2^{\text{sing}}(K_e';\mathbb F_2)$ 经连续映射 $q\circ\pi_N: Y\setminus F\to S$ 推前，直接给出链层面边缘等式，完全绕开了投影图像的非简单性与折叠退化。
- **严谨中间引理与证明**

> **引理 5.1（子午收缩的变分长度界与模二基本链投影公式）**
> 设 $\pi_N: Y\setminus F\to N$ 与权重 $w$ 如第 210–214 行定义，$q_{\text{glue}}:N\to S$ 为沿割缝的商粘合映射。
> 1. 对任意分段 $C^1$ 闭曲线 $\gamma:[0,L]\to Y\setminus F$（按 $g$-弧长参数化），复合闭曲线 $\sigma:=q_{\text{glue}}\circ\pi_N\circ\gamma:[0,L]\to S$ 为 Lipschitz 可求长闭曲线，其变分长度满足 $\ell_S(\sigma)\le \int_0^L w(\gamma(t))\,\dd t = |\gamma|_w$。
> 2. 对引理 3 的每条树边 $e\in T$，投影边界闭链 $D_e:=\sum_{C\subset\partial U_e}(q_{\text{glue}}\circ\pi_N)_*[C]$ 在 $H_1^{\text{sing}}(S;\mathbb F_2)$ 中满足 $[D_e]=\sum_{i=1}^k(\mathbf 1_{p_i^+\in A_e}+\mathbf 1_{p_i^-\in A_e})[\alpha_i]$。
>
> **证明**：(1) 因 $\gamma([0,L])\subset Y\setminus F$ 紧且 $\pi_N$ 在 $Y\setminus F$ 上局部 Lipschitz，故 $\tilde\gamma:=\pi_N\circ\gamma$ 在 $(N,g_N)$ 上 Lipschitz，几乎处处可微且其度量变分长度等于 $\int_0^L |\dot{\tilde\gamma}(t)|_{g_N}\,\dd t$（而 $q_{\text{glue}}$ 在 $\operatorname{int} N$ 及沿 $\partial N$ 切向均保持弧长，故 $\ell_S(\sigma)=\ell_{g_N}(\tilde\gamma)$）。将 $[0,L]$ 分解为开集 $E_+=\gamma^{-1}(\operatorname{int} N)$、开集 $E_-=\gamma^{-1}(Y\setminus(N\cup F))$ 与闭接触集 $E_0=\gamma^{-1}(\partial N)$：在 $E_+$ 上 $\tilde\gamma=\gamma$，$w=1$，$g_N=g_0\le g$，故 $|\dot{\tilde\gamma}|_{g_N}\le |\dot\gamma|_g=w$；在 $E_-$ 上球坐标 $(\theta,\varphi)$ 下 $|\dot{\tilde\gamma}|_{g_N}=R_0|\varphi'|=\frac{1}{\sin\theta}(R_0\sin\theta|\varphi'|)\le w|\dot\gamma|_{g_0}\le w|\dot\gamma|_g=w$；在 $E_0$ 附近光滑法领坐标 $(s,r)$ 下 $\tilde\gamma(t)=(s(t),\max(r(t),0))$，因 $r(t)$ 在 $E_0$ 上恒为 $0$，由一维 Rademacher/Stampacchia 引理知对几乎处处 $t\in E_0$ 有 $r'(t)=0$ 且 $\frac{\dd}{\dd t}\max(r(t),0)=0$，故 $\dot{\tilde\gamma}(t)=(s'(t),0)=\dot\gamma(t)$，结合赤道处 $w=1$ 及 $g_0\le g$ 得 $|\dot{\tilde\gamma}(t)|_{g_N}\le w(\gamma(t))$ 几乎处处成立。积分即得 (1)。
>
> (2) 由引理 3.3，$\partial K_e=\partial U_e$ 避开 $F$，故有限集 $F_e:=K_e\cap F=U_e\cap F$ 完全位于开内部 $U_e$ 中，且 $F_e\cap\{p_1^\pm,\dots,p_k^\pm\}=A_e$。围绕每个 $p\in F_e$ 取两两无交且闭包位于 $U_e$ 内的测地开圆盘 $D_p$（在各球帽内取余纬 $\theta<\theta_0$ 的极冠圆盘），令 $K_e':=K_e\setminus\bigsqcup_{p\in F_e} D_p\subset Y\setminus F$。对紧带边拓扑二维流形 $K_e'$ 作三角剖分，其全部二维单形模二之和 $\Sigma_e\in C_2^{\text{sing}}(K_e';\mathbb F_2)$ 满足 $\partial\Sigma_e = [\partial U_e] + \sum_{p\in F_e}[\partial D_p]$。作用连续映射 $(q_{\text{glue}}\circ\pi_N)_*$：每个双侧极点 $p_i^\pm\in A_e$ 的极冠圆周 $\partial D_{p_i^\pm}$ 沿子午线等角投影为 $N$ 的一条双侧边界圆，重粘为 $[\alpha_i]$；每个单侧极点 $p_j^{\text{one}}\in F_e\setminus A_e$ 的极冠圆周沿子午线投影为 $N$ 的单侧边界圆，重粘映射绕 $\zeta_j$ 同向两周（即路径拼接 $\zeta_j * \zeta_j$），在 $H_1^{\text{sing}}(S;\mathbb F_2)$ 中等于 $2[\zeta_j]=0$。由同调边缘为零立得 (2)。证毕。

---

### 跨步 5.2：自交横穿圈的局部相交数与不可定向四分块行列式多线性（第 235–264 行）

- **最危险的隐含断言**
  引理 5 构造的闭曲线 $\Gamma_P$ 在 $\operatorname{int} N$ 内部**并非简单闭曲线**（不同树段连接弧可能彼此自交），且投影代表元 $D_e$ 与 $\Gamma_P$ 在割缝处并不处于一般横截位置；式 `(12)` 却直接使用同调交数 $[\Gamma_P]\cdot[D_e]=\mathbf 1_{e\in P}\pmod 2$，并在式 `(13)` 中对可能含单侧横穿圈的不可定向曲面证明线性无关及单分支替换。
- **最小反例企图**
  - *企图*：若某条树连接弧在端点移向割缝匹配点 $m_i^\pm$ 的赤道调整段（长 $\le\lambda_i/2$）在推入 $\operatorname{int} N$ 时与相邻连接弧在匹配点法领内发生缠绕自交，是否会在匹配点附近意外多穿割缝 $\alpha_i$ 偶数次或改变第 6 节所需的有向交数符号？
- **能否修复**：**可完全修复**。只要将法领做成显式管状积 $\alpha_i\times[-\rho_0,\rho_0]$：先把每段连接弧整体推入 $N\setminus(\text{全领口})$（即距离 $\partial N$ 严格为 $\rho_0$ 的内缩边界圆上，移动至匹配点 $(m_i,\pm\rho_0)$ 的弧长仅差 $O(\rho_0)$），再用唯一一条法向直线段 $\{m_i\}\times[-\rho_0,\rho_0]$ 垂直穿过 $\alpha_i\times\{0\}$！这样在所有割缝的 $\rho_0$-管状邻域内，$\Gamma_P$ **严格是互不相交的嵌入式法向直线段**（一切自交均被隔离在距离割缝 $\ge\rho_0$ 的 $\operatorname{int} N$ 深处），局部横截交数（无论模二还是第 6 节的整系数有向交数！）均百分之百清晰且等于 $\pm 1$！

---

### 跨步 5.3：消除固定 $b$ 下的 `$o(1)$` 记号与修复第 284 行同调极小化错误（第 265–285 行）

- **最危险的隐含断言**
  1. 第 268–271 行与第 280–282 行在固定有限整数 $b$ 的不等式中写 `$+o(1)$`，掩盖了“图与标记边权 $c_{e_i}$ 须先固定、随后独立选取连接弧容差 $\varepsilon_{\text{conn}}$ 与核部提升容差 $\varepsilon_{\text{core}}$”的存在量词顺序。
  2. **第 284 行（已确认为真实字面错误）**：*“minimizing in its homology class gives a closed geodesic without increasing its length”*。如本报告第零节反例所示，在同调类中极小化一维闭链得到的是多分支测地线链而非单条闭测地线。
- **能否修复**：**可彻底修复**——显式给定两处正容差数值以彻底删除 `$o(1)$`，并将第 284 行严格改写为基于**自由同伦类**的 Cartan 极小闭测地线引理（须先核实四分块中选出的每个代表元确为**单条连通闭曲线**！核查结果：$\xi_j$ 由简单图圈拼接并在单连通帽内替换弧段所得；$\zeta_j$ 为简单闭曲线；$\beta_i$ 为单个边界连通分支的连续投影像；$\Gamma_i$ 由简单图圈 $P_i$ 的交替树路与法向跨缝段首尾相接所得——**四者全部是单条连通闭曲线**！）。
- **严谨中间引理与证明**

> **引理 5.3（单连通代表元向自由同伦极小闭测地线基的转换与显式容差组装）**
> 1. **（Cartan 自由同伦极小化）** 设 $(S,g_S)$ 为紧光滑黎曼流形，$R$ 为任意交换环（取 $R=\mathbb F_2$ 或 $\mathbb Z$）。若连续闭曲线 $\gamma:S^1\to S$ 可求长且其奇异同调类 $[\gamma]\ne 0\in H_1^{\text{sing}}(S;R)$，则在 $\gamma$ 所属的自由同伦类中存在一条光滑常速闭测地线 $\gamma_*:S^1\to S$，使得 $[\gamma_*]=[\gamma]\in H_1^{\text{sing}}(S;R)$ 且 $0<\ell_{g_S}(\gamma_*)\le \ell_{g_S}(\gamma)$。
> 2. **（无 `$o(1)$` 的显式容差选取）** 在面积归一化 $\operatorname{area}_{g_S}(S)=b$ 下：
>    - 若 $q>0$，在第 207 行将引理 4 的 $q$ 条闭曲线提升入 $\operatorname{int} N$ 时，取每条曲线的长度增量严格小于 $\varepsilon_{\text{core}}:=\frac{bL_b}{q}$，则核部总长满足 $\sum_{j=1}^q\ell(\tilde\xi_j) < (32B+q)L_b + bL_b$；
>    - 若 $k>0$，在固定树 $T$、图 $G$ 及引理 2 选出的 $P_1,\dots,P_k$ 与 $e_1,\dots,e_k$ 后，对引理 5 取 $\varepsilon_{\text{conn}}:=\frac{16bL_b^2}{1+\sum_{i=1}^k c_{e_i}}>0$，则 $\sum_{i=1}^k\ell(\Gamma_i)\ell(\beta_i)\le 112bL_b^2 + \varepsilon_{\text{conn}}\sum_{i=1}^k c_{e_i} < 128bL_b^2$。
>    由此四分块共 $b$ 条单条连通闭曲线的配对几何平均总和严格满足 $\le (60b+2l+q)L_b + bL_b \le 63bL_b < 64bL_b$；逐条应用结论 (1) 并按 $\sqrt{A/b}$ 还原面积，即得定理 1 的 $\mathbb F_2$ 部分。
>
> **证明**：仅证 (1)（(2) 为纯代数核算，其中 $2l+q\le 2(2k+l+q)=2b$）。因 $[\gamma]\ne 0\in H_1^{\text{sing}}(S;R)$ 而常值闭曲线同调类为 $0$，自由同伦不变性蕴涵 $\gamma$ 不自由同伦于常值映射。设 $L_*:=\inf\{\ell_{g_S}(\sigma) : \sigma:S^1\to S \text{ 可求长且自由同伦于 }\gamma\}$。任一长度 $<2\operatorname{inj}(S,g_S)$ 的闭曲线必含于测地开球 $B(\sigma(0),\operatorname{inj}(S,g_S))$（可缩！）内从而零同伦，故 $0<2\operatorname{inj}(S,g_S)\le L_*\le \ell_{g_S}(\gamma)<\infty$。取自由同伦于 $\gamma$ 的常速极小化序列 $\sigma_n:S^1\to S$，速率 $\ell_{g_S}(\sigma_n)\to L_*$ 一致有界。由 Arzelà–Ascoli 定理抽一致收敛子列 $\sigma_{n_m}\to \gamma_*$；由变分弧长下半连续性知 $\ell_{g_S}(\gamma_*)\le L_*$。当 $m$ 充分大使 $\sup_{t\in S^1}d_S(\sigma_{n_m}(t),\gamma_*(t))<\operatorname{inj}(S,g_S)$ 时，沿唯一极小测地弦的测地插值给出 $\sigma_{n_m}$ 与 $\gamma_*$ 的自由同伦，故 $\gamma_*$ 自由同伦于 $\gamma$，从而 $\ell_{g_S}(\gamma_*)=L_*$ 且 $[\gamma_*]=[\gamma]\in H_1^{\text{sing}}(S;R)$。对任意参数区间 $[t_0-\delta,t_0+\delta]$（使 $L_*\cdot 2\delta<\operatorname{inj}(S,g_S)$），若 $\gamma_*|_{[t_0-\delta,t_0+\delta]}$ 不是连接两端点的唯一常速极小测地段，在测地凸球内替换为该测地段不改变自由同伦类却严格缩短长度，矛盾！故 $\gamma_*$ 处处局部为常速光滑测地线（即光滑闭测地线）。**将该句替换原稿第 284 行的“minimizing in its homology class”即可彻底消除多分支 1-链漏洞。** 证毕。

---

## 四、§6 可定向曲面的整系数提升（第 286–330 行）

### 跨步 6.1：核部短图浸入切向分离、固定三角剖分合并区域与分裂单射（第 289–295 行）

- **最危险的隐含断言**
  第 290 行将短图微扰为一般位置浸入并在全部交点细分后，所得嵌入图**仅有有限个顶点和有限条严格正长度的边**；第 292 行反复删去分隔两个不同补集连通分支的边内部时，无需重新作可能退化的三角剖分即可持续构造模二边界圈清除该边系数。
- **最小反例企图**
  - *企图*：如第零节第 2 点所述，若原图 $G_0$ 中共享顶点 $v$ 的两条边在微扰后具有相同出射切向量，可在 $v$ 附近振荡相交无穷多次，使细分图含无穷多顶点与边长趋于零的边，直接击穿引理 2 的“有限多重图且 $d_e>0$”假设！
- **能否修复**：**可修复**，须在微扰引理中显式规定每个顶点处各关联半边的出射单位切向量两两互异，并在进入删边循环前固定一对 $(Y,G_1)$ 的单一光滑三角剖分。
- **严谨中间引理与证明**

> **引理 6.1（有限交点一般位置浸入细分与单连通补集约化）**
> 设 $Y$ 为紧光滑可定向闭曲面，$q=\operatorname{rank} H_1(Y;\mathbb Z)\ge 1$，有限多重图 $G_0$ 具连续分段光滑映射 $f_0:G_0\to Y$ 使 $\sum_{e\in E(G_0)}\ell_g(f_0(e)) < \frac{32B+q}{2}$ 且 $(f_0)_*:H_1(G_0;\mathbb F_2)\to H_1(Y;\mathbb F_2)$ 满射。则：
> 1. 存在同伦于 $f_0$ 的分段光滑映射 $f_1:G_0\to Y$，满足总弧长仍严格小于 $\frac{32B+q}{2}$、各顶点像两两互异、每条闭边在 $(0,1)$ 上光滑浸入且不经过任何顶点像、**在每个顶点处所有关联半边的出射单位切向量两两互异**，且所有边内部的自交与互交均为横截二重交点（无三重点）。
> 2. $f_1(G_0)$ 的内部交点总数**有限**；在全部内部交点处细分所得有限嵌入多重图 $G_1\subset Y$ 每条边弧长 $d_e>0$，且存在子图 $G_{\text{fin}}\subset G_1$ 使包含映射诱导**整同构** $H_1(G_{\text{fin}};\mathbb Z)\xrightarrow{\sim} H_1(Y;\mathbb Z)$。
>
> **证明**：(1) 先将顶点像微扰为互异点，将每条边在单射半径管状邻域内用光滑浸入弧逼近；在每个顶点 $v$ 的小法坐标圆盘内旋转各关联半边的局部出射角使其单位切方向两两互异，最后对顶点小邻域外的紧弧段用一维浸入的横截性定理微扰消除切交与三重点，全程控制弧长增量小于 $\frac{32B+q}{2}-\sum\ell_g(f_0(e))$。
>
> (2) 对每个顶点 $v$，因关联半边有限且在 $v$ 处单位切向量互异，由局部泰勒展开存在小半径 $r_v>0$ 使各关联半边在 $B_g(v,r_v)$ 内仅交于 $v$（且不与非关联边相交）。去掉 $\bigcup_v B_g(v,r_v/2)$ 后的剩余弧段为紧区间上的横截光滑浸入，紧集上离散横截交点必有限！故细分所得 $G_1$ 为有限嵌入一维光滑子复形，相邻顶点互异故每边 $d_e>0$，且 $(f_0)_*=(f_1)_*$ 经 $G_1$ 分解故 $H_1(G_1;\mathbb F_2)\to H_1(Y;\mathbb F_2)$ 满射。固定 $(Y,G_1)$ 的一个光滑三角剖分 $\mathcal T$。若子图 $G'\subset G_1$（为 $\mathcal T$ 的子复形）满足 $Y\setminus G'$ 至少有两个连通分支 $R_1,\dots,R_s$（$s\ge 2$），因 $V(G')$ 有限（余维 $2$），取 $Y\setminus V(G')$ 中从 $R_1$ 到 $Y\setminus R_1$ 且横截于 $G'$ 边的光滑路径，其首次离开 $R_1$ 所穿过的边 $e\in E(G')$ 两侧分属 $R_1$ 与某 $R_2\ne R_1$。令 $\Sigma_{R_1}\in C_2(\mathcal T;\mathbb F_2)$ 为所有满足 $\operatorname{int}(\Delta)\subset R_1$ 的二维单形 $\Delta\in\mathcal T_2$ 之和，则 $\partial\Sigma_{R_1}\in Z_1(G';\mathbb F_2)$ 在 $e$ 的每个一维单形上系数均为 $1\pmod 2$，且在 $Y$ 中同调于零；从 $G'$ 中删去 $\operatorname{int}(e)$ 后，$R_1$ 与 $R_2$ 合并，而任意原圈模去 $\partial\Sigma_{R_1}$ 的适当倍数即不经过 $e$ 且保持在 $H_1(Y;\mathbb F_2)$ 中的像，满射性保持。有限步后得补集连通的子图 $G_{\text{fin}}\subset G_1$。取生成森林 $F_0\subset G_{\text{fin}}$，对余边 $e_1,\dots,e_r$，每条 $\operatorname{int}(e_i)$ 局部将小圆盘分为两侧，在连通开流形 $Y\setminus G_{\text{fin}}$ 中连接两侧得仅与 $e_i$ 横截单交的闭曲线 $\lambda_i$。在可定向 $Y$ 上定向 $\lambda_i$ 使基本圈 $\zeta_j$ 满足 $[\zeta_j]_Y\cdot_Y[\lambda_i]=\delta_{ij}\in\mathbb Z$：模二立得 $\iota_*:H_1(G_{\text{fin}};\mathbb F_2)\to H_1(Y;\mathbb F_2)$ 单射（结合满射知 $r=q$）；整系数上配对映射 $\alpha\mapsto(\alpha\cdot_Y[\lambda_i])_{i=1}^q$ 给出 $\iota_*:H_1(G_{\text{fin}};\mathbb Z)\to H_1(Y;\mathbb Z)$ 的左逆，故 $H_1(Y;\mathbb Z)=\operatorname{im}(\iota_*)\oplus K$。因可定向闭曲面 $H_1(Y;\mathbb Z)\cong\mathbb Z^q$ 自由且 $\operatorname{im}(\iota_*)\cong\mathbb Z^q$，比较秩知 $\operatorname{rank}(K)=0$，又 $K\subset\mathbb Z^q$ 无挠，故 $K=0$，$\iota_*$ 为整同构。再接引理 2 与引理 5.3(1) 之前的可缩帽内赤道替换（保持整奇异同调类），核部整基得证。证毕。

---

### 跨步 6.2：带角短边界圆的分离性、层状集全幺模性与投影相交分块消零（第 297–330 行）

- **最危险的隐含断言**
  1. 第 304 行：当 $c_e<1$ 时，$\partial U_e$ 的每个连通分支 $C$ 虽带有限个折角（非光滑子流形），但在 $Y$ 中模二为零即蕴涵 $Y\setminus C$ 恰分成两个连通分支，且远离公共基点 $y_0$ 一侧的闭包挖去极点小盘后定向边界同调于式 `(15)`（`eq:laminar`）。
  2. 第 306–313 行：既包含分离圆极点集又包含单点集 $\{p_j^+\}$（来自弦及 $c_e\ge 1$ 树边所选割缝）的混合集合族仍满足“两两嵌套或无交”，且行消元后纵使某残余集 $R_i$ 同时包含同一割缝的正负两极点 $p_j^+,p_j^-$，所得矩阵行列式仍属 $\{0,\pm 1\}$。
- **最小反例企图**
  - *企图 A*：若某树边 $c_e\ge 1$ 时也不分类而直接取 $\partial U_e$ 的连通分支 $C$，则当 $Y$ 亏格 $\ge 1$ 时，$C$ 可以是 $Y$ 上一条非分离简单闭曲线（例如 $U_e$ 是一个带边界亏格 1 子曲面，其边界由两条同调但各自非分离的经圈 $C_1,C_2$ 组成）！此时 $Y\setminus C_1$ **根本不分离**，不存在“远离基点的一侧”，式 `(15)` 彻底崩溃！——**核查结果**：这恰解释了原稿第 303–304 行按 $c_e\ge 1$ 与 $c_e<1$ 强制分流的精妙与必要性：$c_e\ge 1$ 时直接弃用边界圆而改取长 $\lambda_j<1\le c_e$ 的原割缝（对应单点集 $\{p_j^+\}$），仅对 $c_e<1$ 的树边才使用边界圆，此时由 $w\ge 1$ 知 $\ell_g(C)\le |C|_w\le c_e<1$，被 $\operatorname{sys} H_1(Y,g;\mathbb F_2)\ge 1$（或 $q=0$ 时 $H_1(Y;\mathbb F_2)=0$）强迫满足 $[C]_Y=0$，从而必分离 $Y$！
  - *企图 B*：设所选 $k$ 个集合中，有两个不同标记边选出了**同一个集合** $D_1=D_2$（例如一条弦选了 $\{p_1^+\}$，另一条 $c_e<1$ 的树边选出的分离圆恰好也只围住 $\{p_1^+\}$），按包含关系做“减去极大真子集”时真子集关系的偏序是否退化？——**核查结果**：第 312 行先行调用了“模二线性无关蕴涵坐标矩阵 $V$ 行列式为奇数（非零）”，若 $D_1=D_2$ 则两行相等，$\det V=0$ 为偶数，已被模二行列式为 $1$ 提前排除！
- **能否修复**：**完全成立**；将带角简单闭曲线分离性与层状行消元写成独立代数-拓扑引理即可彻底封死所有边角情形。
- **严谨中间引理与证明**

> **引理 6.2（层状带号关联矩阵的幺模判据）**
> 设有限集 $F=\{p_1^+,p_1^-,\dots,p_k^+,p_k^-\}$（$k\ge 1$），$\mathcal D=\{D_1,\dots,D_k\}$ 为 $F$ 的 $k$ 个子集构成的族，满足**层状条件**：对任意 $1\le a,b\le k$，有 $D_a\subset D_b$ 或 $D_b\subset D_a$ 或 $D_a\cap D_b=\emptyset$。定义 $k\times k$ 整数矩阵 $V_{aj}:=\mathbf 1_{p_j^+\in D_a}-\mathbf 1_{p_j^-\in D_a}$。若 $V\bmod 2$ 在 $\mathbb F_2$ 上可逆，则 $\det V=\pm 1$。
>
> **证明**：由 $\det(V)\equiv 1\pmod 2$ 知 $\det V$ 为奇整数，故 $V$ 无相同行，从而 $D_1,\dots,D_k$ 两两互异且均非空。将 $D_1,\dots,D_k$ 按基数不减重排（重排仅改变 $\det V$ 符号），则 $D_b\subsetneq D_a\implies b<a$。对每个 $a\in\{1,\dots,k\}$，记 $\mathcal M(a)$ 为 $\{D_b : D_b\subsetneq D_a\}$ 中按包含关系的**极大元**指标集。由层状性，对任意互异 $b,b'\in\mathcal M(a)$，因二者互不包含，必有 $D_b\cap D_{b'}=\emptyset$！于是集合 $R_a:=D_a\setminus\bigsqcup_{b\in\mathcal M(a)}D_b$ 满足特征函数无交分解 $\mathbf 1_{D_a}=\mathbf 1_{R_a}+\sum_{b\in\mathcal M(a)}\mathbf 1_{D_b}$。因 $D\mapsto v(D)$ 对特征函数线性，矩阵 $W_{aj}:=\mathbf 1_{p_j^+\in R_a}-\mathbf 1_{p_j^-\in R_a}$ 由 $V$ 的第 $a$ 行减去第 $b\in\mathcal M(a)$（均有 $b<a$）原始行所得，即 $V=LW$，其中 $L$ 为下单位三角整矩阵（$\det L=1$），故 $\det W=\det V$ 为奇数。
>
> 现证 $R_1,\dots,R_k$ 两两无交：反设 $p\in R_a\cap R_c$（$a\ne c$），则 $p\in D_a\cap D_c$；由层状性及 $D_a\ne D_c$，不妨设 $D_a\subsetneq D_c$，则存在某极大真子集 $b\in\mathcal M(c)$ 使 $D_a\subset D_b\subsetneq D_c$，从而 $p\in D_b$，与 $p\in R_c=D_c\setminus\bigcup_{b'\in\mathcal M(c)}D_{b'}$ 矛盾！因 $R_1,\dots,R_k$ 两两无交，对每一列 $j\in\{1,\dots,k\}$：若 $p_j^+,p_j^-$ 落入同一个 $R_a$，则第 $j$ 列全为零；否则 $p_j^+$ 至多落入一个 $R_a$（产生至多一个 $+1$），$p_j^-$ 至多落入另一个 $R_{a'}$（产生至多一个 $-1$），其余项全为 $0$。对阶数 $m$ 归纳证明“每列至多含一个 $+1$ 和一个 $-1$、其余为 $0$ 的 $m\times m$ 整矩阵 $W$ 满足 $\det W\in\{0,\pm 1\}$”：$m=1$ 显然；$m\ge 2$ 时，若某列全零则 $\det W=0$；若某列恰有一个非零元（$\pm 1$），按该列展开后余子阵仍满足同一列性质，由归纳假设得 $\det W\in\{0,\pm 1\}$；若每一列均恰含一个 $+1$ 和一个 $-1$，则各行之和为零向量，故 $\det W=0$。既然 $\det W$ 为奇数，必有 $\det V=\det W=\pm 1$。证毕。

*(注：带角分段光滑简单闭曲线 $C\subset\partial U_e$ 在光滑点处有标准双侧管状短横截弧；若 $Y\setminus C$ 连通则开流形弧连通性给出与 $C$ 横截单交的闭曲线，与 $[C]_Y=0\in H_1(Y;\mathbb F_2)$ 矛盾，故 $Y\setminus C$ 必分离为两连通开集，且不同树边边界无交直接蕴涵远离 $y_0$ 侧的极点集满足引理 6.2 的层状条件。第 321–329 行三阶分块相交矩阵交换第 2、3 列块即成块下三角阵，行列式绝对值为 $|\det J|\cdot|\det U|^2=1$，由可定向闭曲面整相交形式幺模性严格导出整基。)*

---

## 五、§7 横截单交测地线对推论（第 332–342 行）

### 跨步 7.1：乘积极小模二基的无重像性、对径折角严格缩短与模二排列抽取（第 333–340 行）

- **最危险的隐含断言**
  1. 乘积极小模二基中任意两条不同成员 $\gamma_i,\gamma_j$（$i\ne j$）不会共享同一几何轨迹（反向或多重覆盖），且在对径双交 $x,y$ 情形下，用 $\gamma_2$ 的固定半弧分别拼接 $\gamma_1$ 的两段半弧所得的两个新闭曲线 $L_1,L_2$ 在 $x,y$ 处**必然形成非 $\pi$ 的真折角**（故可同时严格缩短长度），并且二者模二同调类之和精确还原 $[\gamma_1]$。
- **最小反例企图**
  - *企图*：在环面或亏格 $2$ 曲面上，能否出现 $\gamma_1,\gamma_2$ 在 $x$ 处横截，在对径点 $y$ 处却相切（使得在 $y$ 处拼接角为平角 $\pi$，即便 $x$ 处能圆化，或者在某极端拼接方式下 $L_1$ 退化为往返折返线段而零同调）？
- **能否修复**：**完全排除**。其一，由测地线二阶常微分方程初值唯一性，$\gamma_1,\gamma_2$ 若在任一点（如 $y$）相切，则作为无向简单闭测地线其轨迹必完全重合，导致 $[\gamma_1]=[\gamma_2]\in H_1(S;\mathbb F_2)$，违背基的线性无关性；故在 $x$ 与 $y$ 两处均严格横截（交角 $\in(0,\pi)$）。其二，因 $\gamma_1\ne\gamma_2$ 轨迹不同且简单，$\beta_1$ 不可能与 $\alpha_1$ 或 $\alpha_2$ 重合，圆化 $x,y$ 处的横截折角使 $\tilde L_1,\tilde L_2$ 长度均严格小于 $\ell(\gamma_1)$，而奇异链分解 $[\alpha_1*\beta_1]+[\bar\beta_1*\alpha_2]=[\alpha_1]+[\alpha_2]+[\beta_1]-[\beta_1]=[\gamma_1]$（在 $\mathbb F_2$ 与 $\mathbb Z$ 上均成立！）迫使其中至少一条不在其余 $2g-1$ 个基元的 $\mathbb F_2$-张成子空间中，替换后严格降低总乘积（因其余 $2g-1$ 条曲线长度均 $\ge\operatorname{sys} H_1(S;\mathbb F_2)>0$）。最后可定向曲面上简单闭曲线双侧自交为零，非奇异 $\mathbb F_2$ 相交阵的 Leibniz 行列式展开必存在一项 $\prod_{i=1}^{2g} M_{i,\sigma(i)}=1$，对角为零自动保证 $\sigma(i)\ne i$，几何平均抽屉原理给出 $\min_i \ell(\gamma_i)\ell(\gamma_{\sigma(i)})\le 64^2 L_{2g}^2\frac{A}{2g}$。

---

## 六、全局常数、量词与待证边界汇总表

| 章节与行号 | 审查项 / 常数链 | 严查结论与风险等级 | 处理建议 |
| :--- | :--- | :--- | :--- |
| **§5 第 284 行** | `"minimizing in its homology class gives a closed geodesic"` | **【真实字面错误 · 必改】** 同调类一维闭链极小元可为不连通多测地线组（哑铃曲面反例），非单条闭测地线 | 改为 `"minimizing in its free homotopy class"`（配合引理 5.3(1) Cartan 定理及四分块代表元均为单条连通闭曲线） |
| **§6 第 290 行** | 短图浸入一般位置微扰并在交点细分 | **【高危拓扑漏项 · 必补】** 未声明共享顶点处出射切方向互异，不能排除趋于顶点的无穷多振荡交点 | 按引理 6.1 补入 `"with distinct outgoing tangent directions at each vertex"`，并在删边循环前固定单一三角剖分 |
| **§4 第 183 行** | 模奇异边缘极大无关边集等价于保满射秩 $q$ 子图 | **【隐含前提依赖 · 须点明】** 该等价性严格依赖顶点集 $V\hookrightarrow Y$ 单射（否则抽象图非闭链可在 $Y$ 中闭合成圈） | 点明因 $1/4$-分离点集顶点互异，$C_0(G_0;\mathbb F_2)\hookrightarrow C_0(Y;\mathbb F_2)$ 单射（引理 4.1） |
| **§3 第 118–120, 146, 155–158 行** | 单侧逼近 $|\nabla f_i|\le 3/2$、Sard–Fubini 可测性、跨尺度横截性与 $\phi>j\delta$ 收敛 | **【压缩过度 · 可由引理 3.1–3.3 补齐】** 常数 $2\times\frac32=3\to 3\times 2\times 4=24 < 25$，加 $\delta$ 内缩 $<1$ 得 $26H_m W$ 精确无误 | 在第 120 行明确二元 Sard 同时作用于不同尺度对 $(R_j,R_{j'})$（$i\ne i'$），支撑第 146 行细化界面双计 |
| **§4–§5 常数链**（第 204, 218, 232, 268, 275, 280–282 行） | $\frac{21}{20}\bigl(b+\frac{2k+4l}{2\pi}\bigr)\xrightarrow{\pi>3} 32B\le 39.2b+16.8l\le 40b+17l$；$W\le\frac{21}{10}b$；$26\cdot\frac{21}{10}+0.5=55.1\le 56$；$2\times 56=112\to 128$；$16\sqrt{b(b-l)}\le 20b-16l$；$60b+2l+q\le 62b<64b$ | **【算术精确 · 建议去 `$o(1)$`】** 全部常数不等式对一切满足 $2k+l+q=b\ge 1$ 的非负整数逐项核实无误（含 $H_{2k}\le 1+\ln(2k)<1+\log_2(2k)\le L_b$ 在 $k\ge 1, 2k\le b$ 时恒成立） | 按引理 5.3(2) 显式指定 $\varepsilon_{\text{conn}}=\frac{16bL_b^2}{1+\sum c_{e_i}}$ 与 $\varepsilon_{\text{core}}=\frac{bL_b}{q}$，删除固定 $b$ 下的 `$+o(1)$` 记号 |
| **外部标准定理边界** | 黎曼余面积公式、光滑三角剖分存在性、闭曲面 $\mathbb F_2/\mathbb Z$ Poincaré 对偶与 Cartan 自由同伦闭测地线定理 | **【外部依赖（在手稿内标为标准定理）】** 手稿未自证此四项基础定理；在光滑紧无边二维黎曼流形范畴内其调用前提均已核实无误 | 若目标为完全形式化（如 Lean），此四项及引理 3.1–6.2 均属于**待证几何基础设施** |
