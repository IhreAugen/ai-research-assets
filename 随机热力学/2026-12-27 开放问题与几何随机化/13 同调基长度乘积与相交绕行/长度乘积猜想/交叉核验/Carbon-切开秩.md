# 切开封帽秩公式 $q+l+2k=b$ 的无三角剖分验证与形式化审查

## 一、原稿瓶颈与现有形式化底座审视

在 [bkp-expanded.tex](../bkp-expanded.tex) 的 Lemma 13（`lem:cut`，第 547–564 行）中，秩公式 $q = b - 2k - l$ 与切开曲面 $N$ 的连通性均依赖三角剖分与胞腔工具：先对连通分支的模二基本二链取边界排除不连通，再用 Euler 示性数恒等式 $\chi(X) = 2 - \dim_{\mathbb F_2} H_1(X;\mathbb F_2)$ 及相对同调对 $(Y,N)$ 计算 $q$。这一路线在以纯奇异一链构造的 [Singular.lean](../Lean/BKP/Singular.lean) 体系内代价高昂。

对照现有形式化模块（[Singular.lean](../Lean/BKP/Singular.lean)、[Induced.lean](../Lean/BKP/Induced.lean)、[Intersection.lean](../Lean/BKP/Intersection.lean)、[Seams.lean](../Lean/BKP/Seams.lean)、[CappedCore.lean](../Lean/BKP/CappedCore.lean)），`H1 F₂ X` 被定义为商空间 `ChainsMod F₂ X = Edges F₂ X ⧸ boundaries F₂ X` 中零边界一链 `ker boundary` 的像。代码库已具备三项无需三角剖分的精确工具：(1) 路径拼接 `join`、反向抵消 `reverse`、无需参数单调的任意三点剖分 `split_path`；(2) 可缩集诱导零同态 `induced_null`；(3) 连通集上局部常值函数必常值的归纳引理 `constant_on`、`constant_of_local` 及局部两侧重叠置换引理 `Sides.overlap`。下文给出完全基于这些底层原语的两步严格证明。

---

## 二、第一步：$\operatorname{codim}_{\mathbb F_2}(\operatorname{im} I) \le k+l$ 的纯粹局部证明与可形式化蓝图

设 $M$ 为连通无边光滑曲面，$A$ 为 $M$ 上 $m = k+l$ 条两两不交的光滑简单闭曲线（`SmoothSimple`，此处甚至无需用到模二独立性），$U = M \setminus \bigcup_{c\in A} C_c$ 为开补集（`Seam.space_open`），$I : H_1(U;\mathbb F_2) \to H_1(M;\mathbb F_2)$ 为包含诱导映射。记零化子 $(\operatorname{im} I)^0 = \{\varphi \in H_1(M;\mathbb F_2)^* : \varphi \circ I = 0\}$。因 $(H_1(M;\mathbb F_2)/\operatorname{im} I)^* \cong (\operatorname{im} I)^0$ 且系数域为 $\mathbb F_2$，只需构造单射线性映射 $\Delta : (\operatorname{im} I)^0 \to \mathbb F_2^A$，即可得 $\operatorname{codim}(\operatorname{im} I) \le |A| = k+l$。

### 1. 局部拉直坐标族与与泛函无关的参照路径

对每个点 $x \in M$ 直接以 $M$ 自身为指标集选定开邻域 $W_x \ni x$：
- 若 $x \in U$，取包含于开集 $U$ 的坐标开球 $W_x \cong (-1,1)^2$（$W_x$ 连通且对 $x$ 线性星形可缩）。
- 若 $x \in C_c$（某条缝 $c \in A$），因 $A$ 有限且各紧支集两两不交，$x$ 避开 $\bigcup_{c'\ne c} C_{c'}$。由 `SmoothSimple` 在周期展开上的处处非零导数与 $[0,1)$ 单射性（紧圆周到 Hausdorff 流形的拓扑嵌入），逆函数定理给出光滑微分同胚 $\psi_x : (-1,1)^2 \xrightarrow{\sim} W_x$，使 $\psi_x(0,0)=x$，$W_x$ 不碰任何 $c'\ne c$，且 $W_x \cap C_c = \psi_x((-1,1)\times\{0\})$。此时 $W_x$ 对 $x$ 可缩，$W_x \cap U = W_x^- \sqcup W_x^+$ 恰为两个连通开半方格，且 $x$ 的任意邻域内均含更小连通子方格 $\psi_x((-\delta,\delta)^2)$ 同时与 $W_x^\pm$ 相交。

**一次性固定拓扑参照数据**（独立于待测泛函 $\varphi$，且**不假定 $U$ 连通，亦不枚举其连通分支个数**）：
1. 在连通流形（从而道路连通）$M$ 上取全局基点 $x_0 \in M$；对每个 $x \in M$ 选定 $M$ 中路径 $\eta_x : x_0 \leadsto x$，对每个 $z \in W_x$ 取 $W_x$ 内从 $x$ 到 $z$ 的线性径向路径 $\sigma_{x,z}$（特例 $\sigma_{x,x}$ 为常值路径），记 $\xi_{x,z} = \eta_x \cdot \sigma_{x,z}$。
2. 在子空间 $U$ 上按“$U$ 内存在连续路径相连”定义道路连通等价关系。用选择公理为每个等价类 $\alpha$ 选代表元 $u_\alpha \in U$ 及 $M$ 中路径 $\tilde\eta_\alpha : x_0 \leadsto u_\alpha$；再对每个 $y \in U$ 选定一条**完全落在 $U$ 内**的路径 $\gamma_y : u_{[y]} \leadsto y$。将 $\gamma_y$ 事先固定能使后续局部原函数成为无需商提升的显式函数，自动保证对 $\varphi$ 的线性性。

### 2. 局部原函数、跨图常值平移与单侧缝上的跃变守恒

任取 $\varphi \in (\operatorname{im} I)^0$。定义两族函数：
- **开补集上的局部原函数**：对 $x \in M$ 与 $y \in W_x \cap U$，置
  $$F_x^{(\varphi)}(y) := \varphi\big([\tilde\eta_{[y]} \cdot \gamma_y \cdot \xi_{x,y}^{-1}]_M\big) \in \mathbb F_2.$$
- **交叠区上的局部势差**（定义在**全部** $W_x \cap W_{x'}$ 上，**包含缝上点**）：对 $z \in W_x \cap W_{x'}$，置
  $$c_{x,x'}^{(\varphi)}(z) := \varphi\big([\xi_{x,z} \cdot \xi_{x',z}^{-1}]_M\big) \in \mathbb F_2.$$

逐项核验三条核心性质（全程仅用 `join`、`reverse`、`induced_null` 与 `constant_on`）：
1. **$c_{x,x'}^{(\varphi)}$ 在全交叠集 $W_x \cap W_{x'}$ 上局部常值**：对 $z \in W_x \cap W_{x'}$，取其道路连通小邻域 $V \subseteq W_x \cap W_{x'}$。对任意 $w \in V$ 及 $V$ 内路径 $\tau : z \leadsto w$，闭路 $\sigma_{x,z}\cdot\tau\cdot\sigma_{x,w}^{-1}$ 落在可缩方格 $W_x$ 内，由 `induced_null` 知其在 `ChainsMod F₂ M` 中为零，故 $\operatorname{edge}(\xi_{x,z}) + \operatorname{edge}(\tau) = \operatorname{edge}(\xi_{x,w})$。对 $x'$ 同理，两式相减消去 $\operatorname{edge}(\tau)$，得 $c_{x,x'}^{(\varphi)}(w) = c_{x,x'}^{(\varphi)}(z)$。
2. **$F_x^{(\varphi)}$ 在 $W_x \cap U$ 上局部常值**：对 $y \in W_x \cap U$，在包含于 $W_x \cap U$ 的道路连通小邻域内任取 $w$ 及路径 $\tau : y \leadsto w$。此时 $[w]=[y]$，$\gamma_y \cdot \tau \cdot \gamma_w^{-1}$ 是**全在 $U$ 内**的闭路，其推前同调类属于 $\operatorname{im} I$，被 $\varphi$ 映为 $0$；同时 $\sigma_{x,y}\cdot\tau\cdot\sigma_{x,w}^{-1}$ 在可缩集 $W_x$ 内亦为零类。相减即得 $F_x^{(\varphi)}(w) = F_x^{(\varphi)}(y)$。
3. **$U$ 上的相容等式**：对 $y \in W_x \cap W_{x'} \cap U$，在 `ChainsMod F₂ M` 中将 $\tilde\eta_{[y]}\cdot\gamma_y$ 抵消，即得
   $$F_{x'}^{(\varphi)}(y) - F_x^{(\varphi)}(y) = c_{x,x'}^{(\varphi)}(y).$$

现在考察任一条缝 $c \in A$（**不区分双侧缝或单侧缝**）。对 $x \in C_c$，连通半方格 $W_x^-, W_x^+$ 上局部常值的 $F_x^{(\varphi)}$ 分别取常值 $a_x^-, a_x^+ \in \mathbb F_2$。定义局部左右差
$$\delta_c^{(\varphi)}(x) := a_x^+ + a_x^- \in \mathbb F_2.$$
注意特征 $2$ 下 $a^+ - a^- = a^+ + a^-$ 对交换左右两侧完全对称。若 $z \in W_x \cap W_{x'} \cap C_c$，取连通子方格 $V \subseteq W_x \cap W_{x'}$ 包含 $z$，使 $V \cap W_x^-$ 与 $V \cap W_x^+$ 皆非空连通。首先 $c_{x,x'}^{(\varphi)}$ 在连通集 $V$（含缝上点 $z$！）上取单一常值 $k \in \mathbb F_2$。其次，完全照搬 [Intersection.lean](../Lean/BKP/Intersection.lean) 中 `Sides.overlap` 的有限双射论证：$W_{x'}$ 的侧标记在连通片 $V \cap W_x^\pm$ 上各取常值，而 $V$ 内更小的 $W_{x'}$-子方格实现两侧，故 $\{V \cap W_x^-, V \cap W_x^+\}$ 必双射对应到 $\{W_{x'}^-, W_{x'}^+\}$（在单侧缝 Möbius 带绕行一圈处恰发生换边置换）。任取 $y_\pm \in V \cap W_x^\pm$，无论是否发生换边，集合 $\{a_{x'}^-, a_{x'}^+\}$ 都等于 $\{a_x^- + k, a_x^+ + k\}$，故在 $\mathbb F_2$ 中
$$\delta_c^{(\varphi)}(x') = (a_x^+ + k) + (a_x^- + k) = a_x^+ + a_x^- + 2k = \delta_c^{(\varphi)}(x).$$
因此 $x \mapsto \delta_c^{(\varphi)}(x)$ 在连通集 $C_c$ 上局部常值，由 `constant_on` 知沿整条缝恒为常数 $\Delta_c(\varphi) := \delta_c^{(\varphi)}(c.\mathrm{base}) \in \mathbb F_2$。映射 $\Delta : \varphi \mapsto (\Delta_c(\varphi))_{c\in A}$ 显然关于 $\varphi$ 线性。

### 3. 单射性 $\ker\Delta = 0$（用 `split_path` 避开 Lebesgue 数剖分）

设 $\Delta_c(\varphi) = 0$（$\forall c \in A$）。对 $x \in U$，$W_x \subseteq U$ 连通故 $F_x^{(\varphi)}$ 在 $W_x$ 上取常值 $v_x$；对 $x \in C_c$，$a_x^+ + a_x^- = 0 \implies a_x^+ = a_x^-$，故 $F_x^{(\varphi)}$ 在整个 $W_x \cap U = W_x^- \sqcup W_x^+$ 上亦取**同一常值** $v_x \in \mathbb F_2$。因 $U$ 在每个拉直图中稠密，对**任意** $z \in W_x \cap W_{x'}$（含缝上点），取使 $c_{x,x'}^{(\varphi)}$ 常值的开邻域并在其中任取一点 $y \in U$，即得对一切 $z \in W_x \cap W_{x'}$ 恒有
$$c_{x,x'}^{(\varphi)}(z) = c_{x,x'}^{(\varphi)}(y) = v_{x'} - v_x.$$

构造奇异一链泛函：对每条连续边 $p : I \to M$，置 $\psi(p) := \varphi([\eta_{p(0)} \cdot p \cdot \eta_{p(1)}^{-1}]_M)$。由 `triangle`、`join`、`reverse`，奇异二单形边界上三条边首尾的 $\eta$ 两两抵消，故 $\psi$ 在 `boundaries F₂ M` 上为零，下降为线性泛函 $\Psi : \mathrm{ChainsMod}\,\mathbb F_2\,M \to \mathbb F_2$。对任意奇异一闭链 $z = \sum_r \alpha_r p_r \in \ker\partial_1$，记线性映射 $E : (M \to_0 \mathbb F_2) \to \mathrm{ChainsMod}\,\mathbb F_2\,M$ 为 $\delta_x \mapsto \operatorname{edge}(\eta_x)$，则 $\sum_r \alpha_r (\operatorname{edge}(\eta_{p_r(0)}) - \operatorname{edge}(\eta_{p_r(1)})) = -E(\partial_1 z) = 0$，从而对一切同调类（**无需用单圈代表**）恒有 $\Psi([z]) = \varphi([z])$。

现固定任意单条连续路径 $p : I \to M$，考察 $h(t) := \psi(p|_{[0,t]}) - (v_{p(t)} - v_{p(0)})$（$t \in [0,1]$，其中 $p|_{[a,b]}$ 即 `p.subpath a b`）。对任意 $t \in I$，由 $p(t) \in W_{p(t)}$ 取闭区间邻域 $[l,r] \in \mathcal N(t)$ 使 $p([l,r]) \subseteq W_{p(t)}$。对任意 $u \in [l,r]$，仿射重参数化子弧 $p|_{[t,u]}$ 全落在可缩集 $W_{p(t)}$ 内，故在 `ChainsMod F₂ M` 中 $\operatorname{edge}(p|_{[t,u]}) = \operatorname{edge}(\sigma_{p(t),p(u)})$，从而
$$\psi(p|_{[t,u]}) = \varphi\big([\eta_{p(t)} \cdot \sigma_{p(t),p(u)} \cdot \eta_{p(u)}^{-1}]_M\big) = c_{p(t),p(u)}^{(\varphi)}(p(u)) = v_{p(u)} - v_{p(t)}$$
（最后一步用到 $\xi_{p(u),p(u)} = \eta_{p(u)}$）。由不要求顺序的 `split_path p 0 t u` 知 $\psi(p|_{[0,u]}) - \psi(p|_{[0,t]}) = \psi(p|_{[t,u]}) = v_{p(u)} - v_{p(t)}$，即 $h$ 在 $I$ 上局部常值。由 `constant_of_local` 得 $h(1) = h(0) = 0$（`constant_edge` 给出 $\psi(p|_{[0,0]}) = 0$），故对每条生成边均有 $\psi(p) = v_{p(1)} - v_{p(0)}$。于是 $\psi$ 经由零维边界算子 $\partial_1$ 分解，在 $\ker\partial_1$ 上恒为零，证得 $\varphi = 0$。故 $\operatorname{codim}(\operatorname{im} I) \le k+l$。

---

## 三、第二步：由交数公理与 $J$ 满射严格导出 $q+l+2k=b$

记 $V_U = H_1(U;\mathbb F_2)$，$V_M = H_1(M;\mathbb F_2)$（$\dim V_M = b$），$V_Y = H_1(Y;\mathbb F_2)$（$\dim V_Y = q$），注意**全程不预设 $V_U$ 有限维**。设 $S_2 = \operatorname{span}([\alpha_1],\dots,[\alpha_k])$，$S_1 = \operatorname{span}([\zeta_1],\dots,[\zeta_l])$，$S = S_2 + S_1 \subseteq V_M$。由 $k+l$ 条缝模二线性独立知 $\dim S = k+l$，$S = S_2 \oplus S_1$。对 $V_M$ 的子空间 $E$，记 $B_M$-正交补 $E^\perp = \{x \in V_M : \forall e \in E,\ B_M(x,e)=0\}$。

1. **夹逼定出 $\operatorname{im} I = S^\perp$**：因 $B_M$ 在 $b$ 维空间 $V_M$ 上对称非退化，$\dim S^\perp = b - \dim S = b - k - l$，且 $(S^\perp)^\perp = S$。由“缝对内点交数为零”（`Common.away`）知 $\operatorname{im} I \subseteq S^\perp$，故 $\dim(\operatorname{im} I) \le b - k - l$。结合第一步 $\dim(\operatorname{im} I) \ge b - (k+l)$，两侧必取等号：
   $$W := \operatorname{im} I = S^\perp, \qquad \dim_{\mathbb F_2} W = b - k - l.$$
2. **计算限制形式 $B_M|_{W\times W}$ 的根基**：记 $\operatorname{rad}(W) = W \cap W^\perp$。因 $W = S^\perp$，有 $W^\perp = (S^\perp)^\perp = S$，故 $\operatorname{rad}(W) = S^\perp \cap S = \ker(B_M|_{S\times S})$。在缝基下 $B_M|_{S\times S}$ 的矩阵为 $\operatorname{diag}(0_k, I_l)$，任一元素 $s = \sum_{i=1}^k a_i[\alpha_i] + \sum_{j=1}^l c_j[\zeta_j] \in S$ 落在 $\ker(B_M|_{S\times S})$ 当且仅当对所有单侧缝配对得 $c_j = 0$（$1\le j\le l$）。故
   $$\operatorname{rad}(W) = S_2, \qquad \dim_{\mathbb F_2}\operatorname{rad}(W) = k$$
   （顺带无微扰地推出双侧缝张成 $S_2 \subseteq \operatorname{im} I$，而单侧缝除零外均不在 $\operatorname{im} I$ 中）。
3. **同构 $W / \operatorname{rad}(W) \cong V_Y$ 与维数公式**：对任意 $u \in V_U$，由 $B_Y$ 非退化及 $J : V_U \twoheadrightarrow V_Y$ 满射，有
   $$J(u) = 0 \iff \forall y \in V_Y,\ B_Y(J(u),y)=0 \iff \forall v \in V_U,\ B_Y(J(u),J(v))=0.$$
   代入“共同内点交数一致” $B_Y(J(u),J(v)) = B_M(I(u),I(v))$ 及 $W = \operatorname{im} I$，上式等价于 $I(u) \in W \cap W^\perp = \operatorname{rad}(W)$。故 $\ker J = I^{-1}(\operatorname{rad}(W))$。由第一同构定理（无需 $\dim V_U < \infty$），满射 $J : V_U \twoheadrightarrow V_Y$ 与复合满射 $V_U \xrightarrow{I} W \twoheadrightarrow W/\operatorname{rad}(W)$ 具有完全相同的核，从而诱导线性同构 $W / \operatorname{rad}(W) \xrightarrow{\sim} V_Y$。因为 $W \subseteq V_M$ 有限维，直接相减得
   $$q = \dim_{\mathbb F_2} V_Y = \dim_{\mathbb F_2} W - \dim_{\mathbb F_2}\operatorname{rad}(W) = (b - k - l) - k,$$
   即 $q + l + 2k = b$。同时，$\ker J = I^{-1}(S_2) = I^{-1}(W \cap S)$ 直接蕴涵 `Common.kill`（$J(u)\ne 0 \implies I(u)\notin S$）。

---

## 四、循环依赖排查（重点：`Intrinsic Y` 与 $U, Y$ 的无三角剖分连通性）

逐步排查证明链的上游输入与下游调用：
- **下游方向无回环**：原稿在面积估计（第 589 行 $2k+l \le b$）、弦预算（第 720 行 $2k \le b$）及最终四分块基的满秩判定（Lemma 18 `lem:blocks` 第 793 行由 $q+l+2k$ 个线性无关类断定生成全空间）中消费 $q+l+2k=b$；这些均发生在封帽核构造之后，未反向用于建立第一步或第二步的前提。
- **上游接口的一处潜在隐性循环及消除**：在 [CappedCore.lean](../Lean/BKP/CappedCore.lean) 第 34 行中，`Lifts.onto` 推导“$J$ 满射”时调用了 `Intrinsic Y`（要求 $Y$ 任意两点距离有限，即 **$Y$ 连通**，后续 `Common.core` 亦要求 $Y$ 连通）；而原稿 Lemma 13 恰是用三角剖分基本二链才证出 $N$ 与 $Y$ 连通！
  - **无三角剖分消解方案 A（直接证 $U$ 连通）**：若 $U = U_1 \sqcup U_2$ 为非空不交开集分解，取指示函数 $f = \mathbf 1_{U_1} : U \to \mathbb F_2$。在第一步的拉直图族上，$f$ 在每个半方格上常值，每条缝 $c$ 上的左右跃变 $\epsilon_c \in \mathbb F_2$ 沿 $C_c$ 常值（单侧缝的 Möbius 邻域去核连通，必有 $\epsilon_{\zeta_j}=0$）。若所有 $\epsilon_c = 0$，则 $U_1, U_2$ 各自吸收两侧皆属自身的缝后成为连通曲面 $M$ 的非空分离开覆盖，矛盾；故集合 $A_1 = \{c \in A : \epsilon_c = 1\}$ 非空。比较全局零维上边缘与局部侧势泛函 $\omega_c = S_c.\mathrm{parity} = B_M([c],\cdot)$（[Intersection.lean](../Lean/BKP/Intersection.lean)）：在每条缝上 $f$ 的跃变与 $\sum_{c\in A_1} S_c.\mathrm{potential}$ 的跃变相消，按第一步第 3 小节完全相同的局部常值归约即得 $\sum_{c\in A_1} B_M([c],\cdot) = 0$。由 $B_M$ 非退化得 $\sum_{c\in A_1}[c] = 0$，与 $A$ 模二线性独立矛盾！由此**无需三角剖分即可先证 $U$（从而 $N, Y$）连通**，彻底切断 `Lifts.onto` 的连通性循环。
  - **无三角剖分消解方案 B**：对奇异一闭链直接用开覆盖 $\{U\} \cup \{\widehat D_d\}_{d=1}^{2k+l}$（$\widehat D_d$ 为略微扩张的可缩帽盘）配合 `split_path` 与 `induced_null` 将帽内顶点沿径向推入领口 $U$，可在不假定 $Y$ 连通的前提下直接证明 $J$ 满射。
- **其余前提的独立性**：`away`、缝矩阵 $\operatorname{diag}(0_k,I_l)$ 与内点 `agrees` 均可由 `Intersection.Sides` 在共同内点拉直图上直接读出（借助 [Seams.lean](../Lean/BKP/Seams.lean) 所引 `surface_simple_loops` 将 $U$ 内类表为光滑单圈之和），不依赖秩公式。唯一真正独立的大定理输入是闭曲面 $M, Y$ 上模二交数 $B_M, B_Y$ 的存在、对称与非退化性，只要上游对偶定理不引用切开秩公式，全链即严格无循环。

---

## 五、不可去掉的假设与精确反例

以下反例表明第一步与第二步中的每项几何与代数假设均不可省去：

1. **去掉“缝两两不交”（第一步即失效）**：在亏格 $g \ge 2$ 的闭可定向曲面 $M$（$b = 2g \ge 4$）上取一对横截相交的**填充简单闭曲线**（filling pair）$A = \{c_1, c_2\}$（每条单独皆光滑嵌入，$|A|=2$），使补集 $U = M \setminus (c_1 \cup c_2)$ 为有限个不交开圆盘之并。此时 $H_1(U;\mathbb F_2)=0$，$\operatorname{codim}(\operatorname{im} I) = 2g \ge 4 > 2 = |A|$。失效根源在于交点 $x \in c_1 \cap c_2$ 邻域被切成**四个象限**而非两个半盘，跨 $c_1$ 的原函数左右差在越过 $c_2$ 时可以翻转，不再沿整条 $c_1$ 常值。同理，在 $T^2$（$b=2$）上取一条自交一次的“8 字形”浸入曲线（子午线拼经线，$|A|=1$），$U$ 为开圆盘，$\operatorname{codim}(\operatorname{im} I)=2>1$。
2. **去掉“缝同调类模二线性独立”（第二步失效）**：取 $M = T^2$（$b=2$），$A = \{\alpha_1, \alpha_2\}$ 为两条不交平行子午线（$k=2, l=0$，$[\alpha_1]=[\alpha_2]$，故 $\dim S = 1 < 2$）。切开封帽后 $U$ 为两开柱面，$Y = S^2 \sqcup S^2$（$q=0$）。第二步其余条件（$B_M, B_Y$ 非退化、`away`、$G_S = 0_2$、`agrees`、$J : H_1(U)\to 0$ 满射）全部成立，但 $q+l+2k = 4 \ne 2 = b$（因 $\dim S^\perp = 1 > b-k-l = 0$）。若只切一条零同调小圆（$k=1,l=0$），得 $Y = T^2 \sqcup S^2$（$q=2$），同样给出 $2+0+2=4 \ne 2$。
3. **混淆单侧缝与双侧缝（改变 $G_S = \operatorname{diag}(0_k,I_l)$ 的零度）**：取 $M = \mathbb RP^2$（$b=1$），沿射影直线 $\zeta_1$ 切开封帽得 $Y = S^2$（$q=0$）。因 $[\zeta_1]\cdot[\zeta_1]=1$（$l=1,k=0$），有 $0+1+0=1=b$；若误作双侧自交零处理（$k=1,l=0$），公式给出 $2 \ne 1$，错在把 $\ker G_S$ 的维数由 $0$ 误算为 $1$。
4. **去掉“$J$ 满射”（非圆盘封帽）**：在 $T^2$（$b=2$）上沿一条子午线 $\alpha_1$（$k=1,l=0$）切开后，一端封圆盘、另一端粘接挖孔环面 $T^2 \setminus D^2$，得闭曲面 $Y \cong T^2$（$q=2$）。此时 $B_M, B_Y$ 非退化、`away`、$G_S=(0)$ 及 `agrees`（两侧在 $\operatorname{im} I = \operatorname{span}[\alpha_1]$ 与 $\operatorname{im} J = 0$ 上皆为零）全成立，唯独 $\operatorname{im} J = 0 \subsetneq H_1(Y;\mathbb F_2)$ 不满射，导致 $q+l+2k = 4 \ne 2$。
5. **去掉“$B_Y$ 非退化”（遗漏封帽留有边界）**：在 $T^2$ 上沿子午线 $\alpha_1$（$k=1,l=0$）切开后不封帽，取带边紧柱面 $Y = N$（$q=1$）并配零交数 $B_Y \equiv 0$。此时 $J$ 为同构（满射）、`agrees` 与 `away` 皆成立，但因 $\ker B_Y \ne 0$ 无法从交数消没推出 $J(u)=0$，导致 $q+l+2k = 3 \ne 2$。
6. **去掉“$B_M$ 非退化”**：代数上取 $V_M = \mathbb F_2^3$，令 $B_M$ 在前两维非退化而以第三基元 $e_3$ 为根基，取 $S = \operatorname{span}(e_3)$（$k=1,l=0, G_S=(0)$），$V_U = V_Y = \mathbb F_2^2$ 配非退化形式，$J = \mathrm{id}$，$I$ 嵌入前两维（$\operatorname{codim}\operatorname{im} I = 1 \le 1$）。其余条件尽数满足，但因 $S = \ker B_M$ 导致 $\dim S^\perp = 3 \ne b-k-l$，得出 $q+l+2k = 4 \ne 3 = b$。
