# 闭可定向黎曼曲面整同调无奇挠的免剖分证明路线研究

本文在只依托稿件 [bkp-expanded.tex](../bkp-expanded.tex) 与现有形式化模块（[CoreIntegral.lean](../Lean/BKP/CoreIntegral.lean)、[Segments.lean](../Lean/BKP/Segments.lean)、[IntersectionFreeRank.lean](../Lean/BKP/IntersectionFreeRank.lean)、[IntersectionTwoMatrix.lean](../Lean/BKP/IntersectionTwoMatrix.lean)、[IntersectionLift.lean](../Lean/BKP/IntersectionLift.lean)、[IntersectionGeodesicSpan.lean](../Lean/BKP/IntersectionGeodesicSpan.lean)、[CoareaBoundaryZero.lean](../Lean/BKP/CoareaBoundaryZero.lean)、[IntersectionGraph.lean](../Lean/BKP/IntersectionGraph.lean)）的前提下，给出闭连通可定向光滑黎曼曲面 $M$ 上排除 $H_1(M;\mathbb{Z})$ 奇挠（从而证明 `Submodule.torsion ℤ (H1 ℤ M) = ⊥` 与 `Module.Free ℤ (H1 ℤ M)`）的最短严密路线。核心结论是：**无需构造弯曲小测地二维单形，无需全局三角剖分或曲面分类，甚至无需处理可能带柄的外部大补域**——只需在局部同心坐标球上构造紧支整数绕数势，并将二稀疏关联矩阵的行指标集截断到“包含于单个坐标球内的小补域族 $F_{\mathrm{small}}$”，即可由 `Mosaic.Signed.twice` 与 `two_torsion_free` 直接导出所有挠元为零。

---

## 一、现有整同调基座与潜在循环陷阱核查

先核对现有代码已经闭合的输入及不能误用的方向：

1. **已闭合且无循环的三大支点**：
   - **有限生成与无二初等挠**：[IntersectionLift.lean](../Lean/BKP/IntersectionLift.lean)（第 42–134 行）利用可定向曲面上单条光滑闭缝的整值读出泛函 `S.seamRead i ℤ hs`（依赖 `AreaForm.band_sign`）以及模二测地缝张成定理 `surface_seam_span F₂`（[IntersectionGeodesicSpan.lean](../Lean/BKP/IntersectionGeodesicSpan.lean) 第 172 行），证明了**每个**模二线性泛函 $H_1(M;\mathbb{F}_2)\to\mathbb{F}_2$ 均可提升为整值线性泛函 $H_1(M;\mathbb{Z})\to\mathbb{Z}$（`lift_form`）。由此推出任意挠元在 `fromInt F₂` 下为零，故必可被 $2$ 整除（`torsion_even`）；结合 `H1 ℤ M` 的有限生成性（`finite_H1 riemannian_intrinsic (local_null_ball ℤ)`）与诺特模上 $\ker(2^k\cdot\mathrm{id})$ 链的稳定化，已严格证出无二挠定理 `two_torsion_free : (2 : ℤ) • z = 0 → z = 0` 与消二律 `cancel_two`。
   - **二稀疏矩阵饱和引理**：[IntersectionTwoMatrix.lean](../Lean/BKP/IntersectionTwoMatrix.lean)（第 60–90 行）定义了列支撑不超过 $2$ 且元素属于 $\{0,1,-1\}$ 的有向行族 `Mosaic.Signed r`，通过奇对称商修正算子 `adjust n a := a / n - (-a) / n` 证明了 `Signed.twice`：若 $n\neq 0$ 且 $n\cdot u \in \operatorname{span}_{\mathbb{Z}}(\mathrm{range}\,r)$，则 **$2\cdot u \in \operatorname{span}_{\mathbb{Z}}(\mathrm{range}\,r)$**。注意结论中的系数 $2$ 恰好与 `two_torsion_free` 无缝咬合。
   - **最短测地细分图与顶点星形拉直**：[Segments.lean](../Lean/BKP/Segments.lean)（第 764–868、1981–2083 行）对任意有限族最短测地段 `Minimizing`（在 `surface_nonBranching (Diagonal.diagonal_C2 M)` 下）构造嵌入图 `S.drawing : CoreIntegral.Drawing M V E`，对任意交换环 $R$（含 $R=\mathbb{Z}$）给出边链分解 `S.chain_sum ℤ`，并在每个图顶点处由 `Radial.surface_star` 将所有关联边同时拉直为切平面 $T_x M\cong\mathbb{R}^2$ 中互异的欧氏单位射线。

2. **必须规避的循环陷阱（为何不能用交数泛函检验反向包含）**：
   在模二情形中，检验一条闭链在 $H_1(M;\mathbb{F}_2)$ 中为零可诉诸模二交形式的非退化性；但在**尚未排除奇挠的 $H_1(M;\mathbb{Z})$ 上，任何整值线性泛函 $\Phi : H_1(M;\mathbb{Z})\to\mathbb{Z}$ 天生消灭全部挠元**。若企图通过对所有测地缝读出泛函求值为零来证明“图补域边界行 $r_f$ 在 $H_1(M;\mathbb{Z})$ 中为零”，至多只能证明 $\mathrm{pathMap}_{\mathbb{Z}}(r_f)$ 是挠元，从而落入严密的逻辑循环。因此，$r_f$ 在 $H_1(M;\mathbb{Z})$ 中为零**必须直接在可缩开集（如单个坐标圆盘）内通过奇异二维链零同调实现**。

---

## 二、零误差仿射细分与端点测地算子（免造小测地二维单形）

设 $z=[c]\in H_1(M;\mathbb{Z})$ 满足挠关系 $n\cdot z=0$（$n\neq 0$）。在奇异一链模 `Edges ℤ M = (C(I, M) →₀ ℤ)` 中，代表闭一链 $c\in\ker\partial_1$ 满足精确链等式
$$
n\cdot c = \sum_{k=1}^N m_k\,\mathrm{face}(\tau_k), \qquad \tau_k\in C(\mathrm{Triangle}, M),\ m_k\in\mathbb{Z}.
$$
若直接在同调商模 `ChainsMod ℤ M` 中逐段把弯曲边换成最短测地线，每次替换与重参数化都会产生新的误差奇异三角形；若再对误差三角形做细分，将陷入无穷递归。下面用**自由链层面的精确抵消细分 + 仅依赖端点的线性测地投影**一次性消除所有误差三角形，且完全不必构造弯曲测地二维单形：

### 1. 标准单形的零重参数化 $K^2$ 仿射细分
在 `Singular.Triangle` $=\{(s,t)\in I^2 : s\le t\}$ 上，对任意正整数 $K$，定义两族仿射嵌入 $\mathrm{Triangle}\to\mathrm{Triangle}$：
- 正立小三角形 $\Delta^+_{i,j}(u,v) := \bigl(\frac{i+u}{K},\,\frac{j+v}{K}\bigr)$（$0\le i\le j < K$，共 $\frac{K(K+1)}{2}$ 个，赋予符号 $+1$）；
- 倒立小三角形 $\Delta^-_{i,j}(u,v) := \bigl(\frac{i+v}{K},\,\frac{j+u}{K}\bigr)$（$0\le i < j < K$，共 $\frac{K(K-1)}{2}$ 个，因 $v-u\le 1\le j-i$ 仍落在 $\mathrm{Triangle}$ 内，赋予符号 $-1$）。

直接核查 `face` $= \mathrm{front} + \mathrm{back} - \mathrm{diag}$：
- $\Delta^-_{i,j}\circ\mathrm{front}$（$u=0$）与 $\Delta^+_{i,j-1}\circ\mathrm{back}$（$v=1$）作为映射 $I\to\mathrm{Triangle}$ **逐点相等**（均为 $w\mapsto(\frac{i+w}{K},\frac{j}{K})$），符号一负一正，在自由模 `Edges ℤ M` 中**精确相消**；
- $\Delta^-_{i,j}\circ\mathrm{back}$（$v=1$）与 $\Delta^+_{i+1,j}\circ\mathrm{front}$（$u=0$）逐点相等（均为 $w\mapsto(\frac{i+1}{K},\frac{j+w}{K})$），精确相消；
- $\Delta^-_{i,j}\circ\mathrm{diag}$（$u=v$）与 $\Delta^+_{i,j}\circ\mathrm{diag}$（$i<j$）逐点相等（均为 $w\mapsto(\frac{i+w}{K},\frac{j+w}{K})$），符号为 $-(-1)+(-1)=0$，精确相消。

唯一未被抵消的恰好是外边界三边的 $K$ 等分算子 $S_K : \mathrm{Edges}\,\mathbb{Z}\,M\to\mathrm{Edges}\,\mathbb{Z}\,M$，$S_K(p) := \sum_{q=0}^{K-1} p\bigl|_{[q/K,(q+1)/K]}$。于是在**未取同调商的自由一链模 `Edges ℤ M` 中**恒有严格等式：
$$
n\cdot S_K(c) = S_K(n\cdot c) = \sum_{k=1}^N m_k\,S_K(\mathrm{face}\,\tau_k) = \sum_{\alpha\in\mathcal{A}} \mu_\alpha\,\mathrm{face}(\sigma_\alpha),
$$
其中 $\{\sigma_\alpha\}_{\alpha\in\mathcal{A}}$ 为全部 $N K^2$ 个小奇异三角形 $\tau_k\circ\Delta^\pm_{i,j}$，$\mu_\alpha = \pm m_k\in\mathbb{Z}$。

### 2. 尺度选取与端点决定型线性测地映射 $\mathcal{G}$
由紧曲面 $M$ 的坐标卡覆盖与黎曼内蕴性，存在统一半径 $r_0>0$（小于单射半径/最短测地球半径及 `local_null_ball ℤ` 半径），使得对任意 $x\in M$，存在单个定向坐标卡 $\varphi_x : U_x\xrightarrow{\sim} B_{\mathbb{R}^2}(0,3)$ 满足：
$$
B_g(x, 2r_0) \subset B_x := \varphi_x^{-1}\bigl(B_{\mathbb{R}^2}(0,1)\bigr) \Subset \widetilde{B}_x := \varphi_x^{-1}\bigl(B_{\mathbb{R}^2}(0,2)\bigr) \subset U_x.
$$
由于 $c$ 的有限支集与 $\tau_1,\dots,\tau_N$ 仅含有限个紧空间上的连续映射，由一致连续性可取充分大的 $K$，使得：
1. $S_K(c)$ 中每条子路径 $p$ 的像直径 $< r_0/2$；
2. 每个小三角形 $\sigma_\alpha(\mathrm{Triangle})$ 的直径 $< r_0/2$，选取其顶点 $x_\alpha := \sigma_\alpha(0,0)$，则 $\sigma_\alpha$ 的三条边及连接其三顶点的任意最短测地段均严格落在内圆盘 $B_\alpha := B_{x_\alpha}$ 中（因为两点距离 $< r_0/2$ 的最短测地段到 $x_\alpha$ 的距离 $< r_0 < 2r_0$）。

记 $V_0\subset M$ 为 $S_K(c)$ 与所有 $\mathrm{face}(\sigma_\alpha)$ 中出现的全部一维单形端点的有限集合，在 $V_0$ 上任取一个全序 $\prec$。对每个无序对 $\{x,y\}\subset V_0$（$x\prec y$，$d(x,y) < r_0/2$），用 `Segments.exists_minimizing` **唯一选定一条**从 $x$ 到 $y$ 的最短测地段 $\gamma_{x,y}$。将这有限条长度非零的最短测地段输入 `Segments.subdivide`，得到有限嵌入正则测地图 $D = S.\mathrm{drawing}$（顶点集 $V$、边集 $E$），其中每条 $\gamma_{x,y}$ 在图边自由模 $C_1(D;\mathbb{Z}) := (E\to_0\mathbb{Z})$ 中对应有向边和 $\widehat{\gamma}_{x,y}\in C_1(D;\mathbb{Z})$（满足 `D.graph.pathMap ℤ` $(\widehat{\gamma}_{x,y}) = \mathrm{edge}\,\mathbb{Z}\,\gamma_{x,y}$）。

现在在 $S_K(c)$ 与 $\{\mathrm{face}(\sigma_\alpha)\}$ 所涉及的有限条奇异一维单形生成的自由 $\mathbb{Z}$-子模上，定义**仅依赖单形端点**的 $\mathbb{Z}$-线性映射 $\mathcal{G} : \mathrm{Edges}_{\mathrm{act}}\,\mathbb{Z}\,M \to C_1(D;\mathbb{Z})$：
$$
\mathcal{G}(p) :=
\begin{cases}
0, & p(0)=p(1),\\
+\widehat{\gamma}_{p(0),p(1)}, & p(0)\prec p(1),\\
-\widehat{\gamma}_{p(1),p(0)}, & p(1)\prec p(0).
\end{cases}
$$
对上一段自由链等式两边直接作用线性映射 $\mathcal{G}$，立刻在图边模 $C_1(D;\mathbb{Z})$ 中得到**不含任何余项的精确等式**：
$$
n\cdot u = \sum_{\alpha\in\mathcal{A}} \mu_\alpha\, w_\alpha \quad \in C_1(D;\mathbb{Z}),
$$
其中 $u := \mathcal{G}(S_K(c))$，$w_\alpha := \mathcal{G}(\mathrm{face}\,\sigma_\alpha)$。同时：
- **图闭链性**：$\mathcal{G}$ 保持零维边缘算子（$\partial_{\mathrm{graph}}\mathcal{G}(p) = [p(1)]-[p(0)]$），而 $\partial_1(S_K(c))=0$、$\partial_1(\mathrm{face}\,\sigma_\alpha)=0$，故 $u\in D.\mathrm{graph}.\mathrm{cyclesZ}$ 且每个 $w_\alpha\in D.\mathrm{graph}.\mathrm{cyclesZ}$；
- **小圆盘支撑**：$\mathrm{face}(\sigma_\alpha)$ 的三对端点间的选定最短测地段均位于 $B_\alpha$ 内，经 `subdivide` 细分后的每条子边自然仍位于 $B_\alpha$ 内，即 $|w_\alpha|\subset B_\alpha$；
- **与原同调类一致**：对 $S_K(c)$ 中每条子路径 $p$，$p$ 与其最短测地段 $\gamma_{p(0),p(1)}$ 拼成的闭路完全落在半径 $< r_0$ 的可缩坐标球内，由 `ShortTrivial.compare`（或坐标卡内 `vanish_in_chart ℤ`）知 $\mathrm{pathMap}_{\mathbb{Z}}(\mathcal{G}(p)) = \mathrm{edge}\,\mathbb{Z}\,p\in\mathrm{ChainsMod}\,\mathbb{Z}\,M$；再由 `Singular.split_path ℤ` 求和得 $\mathrm{pathMap}_{\mathbb{Z}}(u) = [S_K(c)] = [c] = z \in H_1(M;\mathbb{Z})$。

至此，我们**完全没有构造任何弯曲小测地三角形二维单形**，已将问题化归为嵌入图 $D$ 上的精确整边向量等式 $n\cdot u = \sum_\alpha \mu_\alpha w_\alpha$。

---

## 三、局部绕数整势与受限小区域矩阵 $F_{\mathrm{small}}$（解决反向包含难题）

记 $F := \pi_0(M\setminus D)$ 为图补集 $M\setminus D$ 的连通分支集合（注意 $M\setminus D$ 是紧曲面上有限嵌入图紧集 $|D|$ 的开补集；每个非空连通分支若不等于全曲面，其边界必触碰某条开边的两侧带状邻域或某顶点的 `Radial.Star` 开扇区，而顶点与关联边均有限，故 **$F$ 是有限集**）。

### 1. 有向关联行 $r_f$ 的定义与二稀疏性
利用 $M$ 的全局体积定向 `vol`（`SurfaceOrientable M`）：对每条图边 $e\in E$，其开边 `D.interiorEdge e` 是嵌入光滑常速测地开弧（由 `Diagonal.diagonal_smooth` 保证光滑浸入），且与 $D$ 的其余边和顶点有正距离。沿切向量 `γ'(t)` 与 `vol` 定出法向后，`interiorEdge e` 的充分薄管状邻域在 $M\setminus D$ 中恰分为左半带与右半带两个连通开集，从而唯一落入 $F$ 的两个分支 $\mathrm{left}(e), \mathrm{right}(e)\in F$。对每个区域 $f\in F$，定义有向关联行 $r_f \in (E\to_0\mathbb{Z})$：
$$
r_f(e) := \mathbf{1}_{\mathrm{left}(e)=f} - \mathbf{1}_{\mathrm{right}(e)=f} \in \{0, 1, -1\}.
$$
对任意固定列 $e\in E$：若 $\mathrm{left}(e)=\mathrm{right}(e)$，该列全为零；若 $\mathrm{left}(e)\neq\mathrm{right}(e)$，该列恰在 $f=\mathrm{left}(e)$ 取 $+1$、在 $f=\mathrm{right}(e)$ 取 $-1$，其余全为零。因此任意子族 $\{r_f\}_{f\in F'}$（$F'\subseteq F$）**自动满足 `Mosaic.Signed` 的全部条件**（元素属于 $\{0,1,-1\}$ 且每列非零元个数 $\le 2$）。

### 2. 在同心坐标球 $B_\alpha\Subset\widetilde{B}_\alpha$ 内构造小圈 $w_\alpha$ 的紧支整数势
固定任意 $\alpha\in\mathcal{A}$。回想小图闭链 $w_\alpha\in D.\mathrm{graph}.\mathrm{cyclesZ}$ 的几何支集 $|w_\alpha|$ 是内开圆盘 $B_\alpha$ 中的紧集，而外开圆盘 $\widetilde{B}_\alpha\cong B_{\mathbb{R}^2}(0,2)$ 单连通（`vanish_in_chart ℤ` 给出 $H_1(\widetilde{B}_\alpha;\mathbb{Z})=0$），且外环域 $\widetilde{B}_\alpha\setminus\overline{B_\alpha}\cong B_{\mathbb{R}^2}(0,2)\setminus\overline{B_{\mathbb{R}^2}(0,1)}$ **连通**并与 $|w_\alpha|$ 不交。

我们在 $\widetilde{B}_\alpha$ 上构造整值局部跃变势（即 `Germ.Potential` 的 $\mathbb{Z}$ 版本）：
- 在 $\widetilde{B}_\alpha\setminus |w_\alpha|$ 的每个小圆盘上取常值零跃变；
- 在 $|w_\alpha|$ 中每条开边 $e$（$w_\alpha(e)\neq 0$）的小邻域上，取从右半圆盘跳到左半圆盘跃变值为 $+w_\alpha(e)\in\mathbb{Z}$ 的阶跃函数；
- 在 $|w_\alpha|$ 的每个顶点 $v\in B_\alpha$ 处，调用 `Segments.Radial.surface_star`（[Segments.lean](../Lean/BKP/Segments.lean) 第 2075 行）：在径向坐标下，$D$ 在 $v$ 附近精确变直为按 `vol v` 逆时针循环排列的 $d$ 条射线 $e_1,\dots,e_d$，将去心邻域分为 $d$ 个开扇区。绕 $v$ 逆时针走一圈时，跨过每条射线 $e_j$ 的定向跃变恰为 $+w_\alpha(e_j)$（若 $\mathrm{src}(e_j)=v$）或 $-w_\alpha(e_j)$（若 $\mathrm{dst}(e_j)=v$）。因 $w_\alpha\in\mathrm{cyclesZ}$，一周总跃变和为
  $$
  \sum_{\mathrm{src}(e)=v} w_\alpha(e) - \sum_{\mathrm{dst}(e)=v} w_\alpha(e) = (\partial_{\mathrm{graph}} w_\alpha)(v) = 0 \in \mathbb{Z}!
  $$
  故扇区阶跃函数在 $v$ 的小邻域内单值闭合，与开边阶跃势在重叠处相差局部常数，构成 $\widetilde{B}_\alpha$ 上良定义的 $\mathbb{Z}$-值 `Potential`。

选定基点 $y_0\in \widetilde{B}_\alpha\setminus\overline{B_\alpha}$。因 $H_1(\widetilde{B}_\alpha;\mathbb{Z})=0$，沿路径积分 `Germ.local_val`（将系数从 $\mathbb{F}_2$ 换为任意交换群 $\mathbb{Z}$，证明逐字相同）给出单值函数 $\Phi_\alpha : \widetilde{B}_\alpha\to\mathbb{Z}$，它在 $\widetilde{B}_\alpha\setminus |w_\alpha|$ 上局部常值，且在基点所在的**连通外环域 $\widetilde{B}_\alpha\setminus\overline{B_\alpha}$ 上恒等于 $0$**。将其与开集 $M\setminus\overline{B_\alpha}$ 上的零函数粘合（两者在交集 $\widetilde{B}_\alpha\setminus\overline{B_\alpha}$ 上同为零），即得**全局定义在 $M$ 上的整数势 $\Phi_\alpha : M\to\mathbb{Z}$**，满足三条性质：
1. 在 $M\setminus\overline{B_\alpha}$ 上 $\Phi_\alpha \equiv 0$；
2. 在 $M\setminus |w_\alpha| \supseteq M\setminus D$ 上 $\Phi_\alpha$ 局部常值，从而在每个连通补域 $U_f$（$f\in F$）上取单一整数常值 $n_{\alpha,f}\in\mathbb{Z}$；
3. 跨过 $D$ 的任意边 $e\in E$（无论 $e$ 是否在 $B_\alpha$ 内；若 $e\notin\mathrm{supp}(w_\alpha)$，两侧在 $M\setminus|w_\alpha|$ 中连通，跃变为 $0=w_\alpha(e)$），均有
   $$
   w_\alpha(e) = \Phi_\alpha(\mathrm{left}\,e) - \Phi_\alpha(\mathrm{right}\,e) = \sum_{f\in F} n_{\alpha,f}\,r_f(e).
   $$

### 3. 截断到小补域族 $F_{\mathrm{small}}$ 与反向包含的一步闭合
现在处理用户指出的最关键难点：**若某个补域 $U_f$（如外部大区域）跨越整个曲面甚至包含柄，为何 $r_f$ 在 $H_1(M;\mathbb{Z})$ 中为零？**

答案令人极为愉快——**大补域的系数 $n_{\alpha,f}$ 恒等于零，根本无需进入矩阵！** 定义受限小补域指标集：
$$
F_{\mathrm{small}} := \bigl\{ f\in F : \exists \alpha\in\mathcal{A},\ U_f \subseteq \overline{B_\alpha} \bigr\}.
$$
对任意 $\alpha\in\mathcal{A}$ 与任意**不属于** $F_{\mathrm{small}}$ 的区域 $f\in F\setminus F_{\mathrm{small}}$：按定义必有 $U_f\not\subseteq \overline{B_\alpha}$，故存在点 $y_*\in U_f\setminus\overline{B_\alpha}$。由性质 1 知 $\Phi_\alpha(y_*)=0$，再由性质 2（$U_f$ 连通且 $\Phi_\alpha$ 在 $U_f$ 上常值）立刻推出
$$
n_{\alpha,f} = \Phi_\alpha(y_*) = 0 \qquad (\forall \alpha\in\mathcal{A},\ \forall f\in F\setminus F_{\mathrm{small}})!
$$
因此每个 $w_\alpha$（从而 $n\cdot u = \sum_\alpha \mu_\alpha w_\alpha$）**仅由小补域行族 $\{r_f : f\in F_{\mathrm{small}}\}$ 整系数张成**：
$$
n\cdot u \in \operatorname{span}_{\mathbb{Z}}\{r_f : f\in F_{\mathrm{small}}\}.
$$
对有限受限行族 $\{r_f\}_{f\in F_{\mathrm{small}}}$ 应用 [IntersectionTwoMatrix.lean](../Lean/BKP/IntersectionTwoMatrix.lean) 的 **`Mosaic.Signed.twice`**，因 $n\neq 0$，直接得到：
$$
2\cdot u \in \operatorname{span}_{\mathbb{Z}}\{r_f : f\in F_{\mathrm{small}}\}, \quad\text{即}\quad 2\cdot u = \sum_{f\in F_{\mathrm{small}}} c_f\,r_f\ \ (c_f\in\mathbb{Z}).
$$

最后验证**对每个 $f\in F_{\mathrm{small}}$ 均有反向包含 $\mathrm{pathMap}_{\mathbb{Z}}(r_f) = 0 \in H_1(M;\mathbb{Z})$**：
1. **$r_f$ 本身是图闭一链（$r_f\in D.\mathrm{graph}.\mathrm{cyclesZ}$）**：在任意顶点 $v\in V$ 的 `Radial.surface_star` 扇区邻域中，指示函数 $\mathbf{1}_{U_f} : M\setminus D\to\{0,1\}\subset\mathbb{Z}$ 在各开扇区上取常值，逆时针绕 $v$ 一周跨过关联射线 $e_j$ 的跃变恰为 $\pm r_f(e_j)$；一周总跃变必归零，故 $(\partial_{\mathrm{graph}} r_f)(v)=0$。
2. **$r_f$ 严格支撑在单个可缩坐标圆盘 $\widetilde{B}_\alpha$ 内**：因 $f\in F_{\mathrm{small}}$，存在 $\alpha$ 使 $U_f\subseteq\overline{B_\alpha}$。凡满足 $r_f(e)\neq 0$ 的边 $e$，其开边必贴着 $U_f$（因 $\mathrm{left}(e)=f$ 或 $\mathrm{right}(e)=f$），故整条闭边 $\mathrm{range}(D.\mathrm{path}\,e) = \overline{\mathrm{interiorEdge}\,e} \subseteq \overline{U_f} \subseteq \overline{B_\alpha} \subset \widetilde{B}_\alpha$。
3. **局部零同调消灭 $r_f$**：在图闭链 $r_f$ 的生成环分解（`CoreIntegral.loops_span ℤ`）下，每条简单图圈都完全落在与欧氏圆盘 $B_{\mathbb{R}^2}(0,2)$ 同胚的开集 $\widetilde{B}_\alpha$ 内；由 `vanish_in_chart ℤ`（$H_1(\widetilde{B}_\alpha;\mathbb{Z})=0$）推至 $M$ 即得 $\mathrm{pathMap}_{\mathbb{Z}}(r_f) = 0\in\mathrm{ChainsMod}\,\mathbb{Z}\,M$。

将 `D.graph.pathMap ℤ` 作用在 $2\cdot u = \sum_{f\in F_{\mathrm{small}}} c_f r_f$ 两边，立刻得出：
$$
2\cdot z = \mathrm{pathMap}_{\mathbb{Z}}(2\cdot u) = \sum_{f\in F_{\mathrm{small}}} c_f\,\mathrm{pathMap}_{\mathbb{Z}}(r_f) = 0 \in H_1(M;\mathbb{Z}).
$$
最后调用已编译的 `IntersectionLift.two_torsion_free`，由 $2\cdot z = 0$ 直接推出 **$z = 0$**！由此 `Submodule.torsion ℤ (H1 ℤ M) = ⊥` 获证；再配合有限生成性 `finite_H1` 与主理想整环 $\mathbb{Z}$ 上有限生成无挠模必自由（Mathlib 标准定理，已在 [IntersectionFreeRank.lean](../Lean/BKP/IntersectionFreeRank.lean) 第 20 行用于 `FreePart`）及 `surface_integral_rank`，即得 $H_1(M;\mathbb{Z})\cong \mathbb{Z}^b$（$b=\mathrm{modTwoRank}\,M$）。

---

## 四、其他候选路线的对比评估

除上述“$S_K+\mathcal{G}$ 细分 + $F_{\mathrm{small}}$ 截断 + `Mosaic.Signed.twice`”主路线外，我们检验了另外两条可能路线，结论均为**主路线明显更省代码**：

| 路线 | 核心机制 | 所需额外输入与阻塞点 | 评估 |
| :--- | :--- | :--- | :--- |
| **主路线（推荐）** | 零误差 $K^2$ 仿射细分 $\to$ 端点线性测地映射 $\mathcal{G}$ $\to$ 同心圆盘紧支整势 $\Phi_\alpha$ $\to$ $F_{\mathrm{small}}$ 截断 $\to$ `Signed.twice` + `two_torsion_free` | 无需处理大补域、无需造测地二维单形、无需光滑鼓包切除；全部重用 `Segments.subdivide`、`Radial.surface_star`、`Mosaic.Signed.twice`、`two_torsion_free` | **最短且零风险** |
| **替代路线 A：全局细星形网格增广或 `CoareaBoundaryZero` 整系数化** | 预先往 `subdivide` 中塞入覆盖全曲面 $M$ 的小星形测地三角形网使**所有** $U_f$ 都小，或仿照 [CoareaBoundaryZero.lean](../Lean/BKP/CoareaBoundaryZero.lean) 用光滑截断函数逐步切掉大补域 $U_f$ 的内部 | 前者需在无平面 Jordan 曲线定理下证明弯曲测地三角形在拓扑上分隔中心点与外球边界；后者需把 `CoareaBoundaryZero` 的 `Tame` 水平集切除从无定向 $\mathbb{F}_2$ 全面重写为带诱导边界定向的 $\mathbb{Z}$ 版本，并需先磨光图顶点的角点 | 被 $F_{\mathrm{small}}$ 截断技巧完全省去，无需实施 |
| **替代路线 B：奇素数 $\mathrm{ZMod}\,p$ 泛函直接提升（仿 `IntersectionLift`）** | 证明每个 $g : H_1(M;\mathbb{Z}/p\mathbb{Z})\to\mathbb{Z}/p\mathbb{Z}$ 均可提升为 $H_1(M;\mathbb{Z})\to\mathbb{Z}$，再仿 `two_torsion_free` 消去 $p$-挠 | $p=2$ 时特征群 $\{\pm 1\}\subset\mathbb{R}^\times$ 给出**实线丛**，横截截面零点是一维光滑闭曲线（即测地缝）；但奇素数 $p>2$ 时单位根 $e^{2\pi i k/p}\in\mathbb{C}^\times$ 给出**复线丛（实秩 2）**，二维曲面上横截截面的零点是**孤立点**而非曲线！要消去孤立零点必须先在曲面上建立孤立奇点绕数指标和定理（$p\sum m_j = 0\Rightarrow \sum m_j=0$）及成对零点沿弧配对消去手术 | 几何维数发生本质跳变，形式化工程量远大于主路线 |

---

## 五、最小新增形式化组件清单与依赖闭环

将主路线落地为 Lean 代码时，逻辑依赖链严格单向（`Segments` + `Singular` + `Germ(ℤ)` + `IntersectionTwoMatrix` + `IntersectionLift` $\Longrightarrow$ `torsion_free_H1`），**不依赖** `FullTarget`、`Lattice` 或任何尚未闭合的整基定理：

1. **`Triangle` 的 $K^2$ 精确链细分引理（纯代数/连续映射层，约 80 行）**：
   定义 $\Delta^+_{i,j}, \Delta^-_{i,j}$，在 `Edges ℤ M` 中证明 $S_K(\mathrm{face}\,\tau) = \sum \pm\mathrm{face}(\tau\circ\Delta^\pm_{i,j})$，并由 `Singular.split_path ℤ` 证明 $[S_K(c)] = [c]$。
2. **开测地边两侧分支映射与 `Radial.Star` 循环跃变恒等式（约 120 行）**：
   利用 `D.regular` 与光滑浸入开弧的局部法向坐标给出 `left e, right e : π₀(M \ D)` 及 $\pi_0(M\setminus D)$ 的有限性；利用 `Segments.Radial.surface_star` 的切平面射线循环序证明：(a) 对任意 $w\in D.\mathrm{graph}.\mathrm{cyclesZ}$，绕顶点 $v$ 的跃变和等于 $(\partial_{\mathrm{graph}} w)(v)=0$；(b) 对任意补域 $f$，$\partial_{\mathrm{graph}} r_f = 0$。
3. **`Germ.local_val` 的交换群/$\mathbb{Z}$ 参数化及同心球紧支势引理（约 90 行）**：
   将 `Germ.Potential` 从固定 $\mathbb{F}_2$ 泛化到加法交换群（或直接实例化于 $\mathbb{Z}$），在单连通外球 $\widetilde{B}_\alpha$ 的外环域选基点积分得到外侧为零的 $\Phi_\alpha : M\to\mathbb{Z}$，导出 $w_\alpha = \sum_{f\in F_{\mathrm{small}}} n_{\alpha,f} r_f$。
4. **无挠主定理组装（约 50 行）**：
   串联 $\mathcal{G}$、$F_{\mathrm{small}}$ 上的 `Mosaic.Signed.twice`、`CoreIntegral.loops_span ℤ` + `vanish_in_chart ℤ`（给出 $f\in F_{\mathrm{small}}$ 时 $\mathrm{pathMap}_{\mathbb{Z}}(r_f)=0$）以及 `IntersectionLift.two_torsion_free`，输出 `Submodule.torsion ℤ (H1 ℤ M) = ⊥` 与 `Module.Free ℤ (H1 ℤ M)`。
