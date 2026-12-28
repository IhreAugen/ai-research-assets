# 逆向逐项审读报告：§7 单交引理、附录 B–C 与顶层语义桥接的纸面–Lean 证明对照

**审读准则**：按作者新交稿标准——**论文（[bkp-expanded.tex](../bkp-expanded.tex)，现 35 页 / 1215 行）中的每一项证明步骤均须在 Lean 代码库中有实质性的形式化对应，绝不因主定理编译通过而推定辅助引理或纸面论证路线已被覆盖**。本报告对 §7（`lem:once`、`cor:pair` 及文末形式化说明）、附录 B（`app:surface`）、附录 C（`app:free`）以及新增的 `SingleSign*`、`Statement`、`SimplexFunctor`/Mathlib 模块作逆向逐行核对，标出所有**“纸面采用便捷论证、Lean 实则换用不同证明”**的步骤，评估其对数学命题的影响，给出**最小且精确的英文 LaTeX 修订建议**，并列出全库**真实未覆盖或被绕开的纸面辅助命题清单**。

---

## 一、顶层桥接与最新模块专项核查（`SingleSign*`、`Statement`、`Simplex*`）

在逐行拆解 §7 与附录之前，先核查作者新增的三组关键收口模块及文末对照段（[bkp-expanded.tex](../bkp-expanded.tex) 第 1014–1018 行）：

### 1.1 `SingleSign*`：从“非零代数交”到“精确等于 $+1$”的形式化机制
- **涉及文件与核心定理**：
  - [SingleSignBound.lean](../Lean/BKP/SingleSignBound.lean)：`SingleSign.step_diff`（第 28 行）、`SingleSign.single`（第 101 行）、`SingleSign.row_bound`（第 147 行）、`SingleSign.intersection_bound`（第 157 行）、`SingleSign.unit_of_ne`（第 166 行）。
  - [SingleSignPair.lean](../Lean/BKP/SingleSignPair.lean)：`bkp_unit_pair`（第 34 行）。
  - [SingleSignSurface.lean](../Lean/BKP/SingleSignSurface.lean)：`CanonicalSurface.unit_pair`（第 18 行）。
- **纸面与 Lean 路线对照**：
  - 纸面 `cor:pair`（第 1008 行）写道：*“The unique transverse meeting contributes one sign to the integral intersection number. Interchanging the two curves if necessary gives $+1$.”*
  - **Lean 实际证明方式（局部阶跃值域界 + 模二非零排零，而非局部雅可比行列式求号）**：
    1. `SingleSign.single` **并未**在唯一横截交点 $z$ 处用坐标切向量行列式直接算出局部交数为 $\pm 1$；而是取光滑简单闭测地线 $c$ 的一条管状有向带 `Ribbon`（其局部阶跃势仅取值于 $\{0, m\}$，$m = B.\mathrm{face}\, V \in \{1, -1\}$），利用第二条闭路 $d$ 与 $c$ 仅交于单点 $z$，把 $z$ 隔离在单个开参数区间（内部点走 `inside` 第 116 行；若交点恰好落在周期接缝 $d(0)=d(1)$ 处，走 `at_join` 第 125 行利用首尾势严格相消），而在其余闭集上沿连通分支势恒定，从而整条闭路上的总跃变归结为单次局部阶跃差 $B.\mathrm{step}\, 0\, m\, (d(b)) - B.\mathrm{step}\, 0\, m\, (d(a)) \in \{0, m, -m\} \subseteq \{0, 1, -1\}$（`step_diff`）。
    2. `bkp_unit_pair`（第 49–54 行）再由 `V.form_reduce` 将整交数模 $2$ 约化到 `surfaceForm M [c]₂ [d]₂ = 1`，排除 $0$，遂由 `unit_of_ne` 推出 $\langle [c]_{\mathbb{Z}}, [d]_{\mathbb{Z}} \rangle \in \{1, -1\}$。
    3. 若值为 $-1$，直接交换 $(c, d) \mapsto (d, c)$（第 68–79 行）：利用 `V.skew` 得交数变为 $+1$，同时 `LinearIndependent.pair_symm_iff`、`surfaceForm_symmetric`、`mul_comm` 保持整同调线性无关、模二交数 $1$、唯一交点 $\{x\}$、单位切向量线性无关及长度乘积上界。
- **判定**：不改变任何数学命题，且比直接计算定向切向量夹角符号更稳健（自动兼容接缝交点与无需验证第二条曲线在交点邻域的单射性）。

### 1.2 `Simplex*` 与 Mathlib `singularHomologyFunctor` 的三层同构链
- **涉及文件与核心定理**：
  - [Simplex.lean](../Lean/BKP/Simplex.lean) / [SimplexComparison.lean](../Lean/BKP/SimplexComparison.lean)：`Simplex.triangleHomeo`（第 38 行，显式重心同胚 $(s,t) \mapsto (1-t, t-s, s)$）、`Simplex.standard`（第 232 行，`Singular.H1 R X ≃ₗ[R] Simplex.H1 R X`）及 `Simplex.standard_loop`（第 238 行）。
  - [SimplexChain.lean](../Lean/BKP/SimplexChain.lean) / [SimplexClasses.lean](../Lean/BKP/SimplexClasses.lean)：`Simplex.quotientIso`（第 88 行，将 `ker ∂₁ / im ∂₂` 与 Mathlib 范畴同调函子 `((singularHomologyFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R)).obj (TopCat.of X)` 识别）及 `Simplex.mathlibEquiv_loop`（第 115 行，验证 `Singular.loopClass R p` 精确映为单个标准 $1$-单形 `StdSimplex.homeomorphI` 诱导的同调类 `pathClass R X p`）。
  - [SimplexFunctor.lean](../Lean/BKP/SimplexFunctor.lean)：`Simplex.singularFunctor`（第 34 行）与 **`Simplex.mathlibNatIso`**（第 119 行，`singularFunctor R ≅ (singularHomologyFunctor _ 1).obj (ModuleCat.of R R)` 的函子自然同构）。
  - [SimplexCoefficients.lean](../Lean/BKP/SimplexCoefficients.lean) / [SimplexBounds.lean](../Lean/BKP/SimplexBounds.lean) / [SimplexMathlib.lean](../Lean/BKP/SimplexMathlib.lean)：把主定理与有向单交定理平移到标准单形与 Mathlib 同调函子上。
- **判定**：彻底消除了“有序直角三角形模型 `Singular.H1`（定义为 `(ker ∂₁).map mkQ`）是否与标准重心单形奇异同调一致”的外部语义依赖；自然同构与单条闭路类的逐点对应均已形式化闭环。

### 1.3 `Statement.lean` 与文末 *Relation to the formal proof* 的滞后项
- **涉及文件与核心定理**：[Statement.lean](../Lean/BKP/Statement.lean) 中的 `AreaFormula`（第 37 行）、`Statement.area_formula`（第 47 行）、`Statement.product`（第 52 行）、`Statement.pair`（第 87 行），以及顶层核验文件 [Verify.lean](../Lean/Verify.lean)（第 112–132 行）。
- **核查发现**：
  1. `Statement.product` 与 `Statement.pair` 仅输入紧致连通 Hausdorff 光滑二维流形及光滑黎曼丛（**无需预先给定 `MetricSpace` 或 `IsRiemannianManifold`**），同调与 Betti 数直接采用 Mathlib 的 `singularHomologyFunctor`，同时输出经典局部坐标 Gram 行列式积分恒等式 `AreaFormula M A`（对任意可测胞腔分解给出 `IntegrableOn` 与 $A = \sum_i \int \sqrt{\det(g_{ab})}\, dx^1 dx^2$），并在 `Statement.pair` 中同时给出精确代数交 $= +1$、$64^2 L_{2g}^2 (A/(2g))$ 与 $(131 \log(2g))^2 A/g$。
  2. **纸面滞后点**：[bkp-expanded.tex](../bkp-expanded.tex) 第 1015–1018 行（*Relation to the formal proof*）仍只提及 `BKP.bkp_signed_pair`（*“The nonzero signed intersection…”*），漏掉了已证出精确 $+1$ 交数的 `BKP.bkp_unit_pair`、顶层无预设度量的 Mathlib 同调版定理 `BKP.Statement.product` / `BKP.Statement.pair` 以及函子自然同构 `BKP.Simplex.mathlibNatIso`。此外，中文说明文档 [模二证明核对.md](../Lean/模二证明核对.md) 第 30 行仍保留旧句 *“未把两个面积定义全局相等另作定理”*，亦已被 `Density.surfaceArea_eq_gram` 与 `Statement.area_formula` 超越。
- **英文 LaTeX 修订建议（[bkp-expanded.tex](../bkp-expanded.tex) 第 1014–1018 行）**：
  ```latex
  \paragraph{Relation to the formal proof.}
  Theorem~\ref{thm:main} is formalized as \texttt{BKP.surface\_full} and \texttt{BKP.bkp\_product}.
  Corollary~\ref{cor:pair}, including the unit signed intersection $+1$ and the length bound in Conjecture~3.9,
  is formalized as \texttt{BKP.bkp\_unit\_pair} (building on \texttt{BKP.bkp\_signed\_pair}).
  The natural isomorphism between our right-triangle singular $H_1$ functor and Mathlib's
  \texttt{singularHomologyFunctor}, together with metric-bundle statements directly including the
  coordinate Gram-determinant area formula, is given in \texttt{BKP.Simplex.mathlibNatIso},
  \texttt{BKP.Statement.product}, and \texttt{BKP.Statement.pair}.
  ```

---

## 二、§7 引理 23（`lem:once`）与推论 2（`cor:pair`）逐行逆向核对

核对范围：[bkp-expanded.tex](../bkp-expanded.tex) 第 971–1012 行对照 [Pair.lean](../Lean/BKP/Pair.lean)、[PairMetric.lean](../Lean/BKP/PairMetric.lean)、[SurfacePair.lean](../Lean/BKP/SurfacePair.lean)、[SurfaceBounds.lean](../Lean/BKP/SurfaceBounds.lean)、[SingleSignPair.lean](../Lean/BKP/SingleSignPair.lean)。

### 2.1 逐行路线对照表

| 纸面位置与论证步骤 | Lean 对应文件与定理名 | 纸面 vs Lean 证明路线差异与覆盖判定 |
| :--- | :--- | :--- |
| **L975**：取长度乘积最小的模二基，由引理 6、7 取为简单闭测地线，上界承自定理 1 | [Pair.lean](../Lean/BKP/Pair.lean) `Loop.shortest` (L658), `Family.best_regular` (L1432), `Protected.geodesic` (L845) | **路线差异（等价）**：纸面先在有限个有序模二基上取极小（§4 L394 曾借有限三角剖分证 $H_1(X;\mathbb{F}_2)$ 有限）；Lean 不经三角剖分（`Surface.surface_H1_finite` 用有限细网），直接在紧乘积空间 $[0,L]\times X^I$ 上极小化长度乘积，再由半周最短性 `Protected.halves` 导出常速闭测地线。 |
| **L977–981 (`lem:once` 第一段)**：若两条不同基曲线交点非横截，则切线共线；**“由测地线方程唯一性迫使像集相同”**，而简单闭曲线正反向同属一个模二同调类，与线性无关矛盾 | [PairMetric.lean](../Lean/BKP/PairMetric.lean) `SmoothSquare.normal_form` (L979), `SmoothSquare.initial_data` (L1013), `germ_law_of_square` (L1114)；[Pair.lean](../Lean/BKP/Pair.lean) `germ_propagation` (L1047), `Protected.trace_class` (L1007), `distinct_transverse` (L1134) | **重大证明替换 #1 + 纸面跳步**：<br>1. **未用测地线 ODE**：`PairMetric` 虽定义了联络方程接口 `ChartEquation`，但**从未在黎曼流形上实例化**；[SurfacePair.lean](../Lean/BKP/SurfacePair.lean) L25 传入的是 `Or.inl (Diagonal.diagonal_C2 X)`，即仅用对角附近 $d^2 \in C^2$ 的离散最小作用量平衡式 $b\,\nabla_1 d^2(u,p)+a\,\nabla_1 d^2(u,q)=0$（`radial_balance` L865）把短测地弧拉直为正规形 $P(D(\gamma(t)))=t v$，再用逆函数定理得局部芽包含 `Trace c ⊆ Trace d` 并沿连通区间传播为全局迹包含。<br>2. **纸面隐式跳步**：测地初值或轨迹集合相等 `Trace c = Trace d` 只给出**集合相等**（甚至未直接给出重参数化相等）；Lean 专门用 50 行连通归纳证明了 `Protected.trace_class`（若非零类闭路轨迹落入受保护简单闭路 $v$ 的迹，则必有 `u.cls = v.cls`）。 |
| **L982–989 (`lem:once` 第二段)**：假定交于两异点 $p\ne q$，各裂成两段 $a_1,a_2$ 与 $b_1,b_2$；$a_1\cup a_2$ 由 $a_1\cup b_1, a_2\cup b_1$ 生成故其一可替换 $a$，不妨 $a_1\cup b_1$ 且 $a_1\le b_2$；在 $p$ 处两条边横截成真角，**“角点小邻域强凸，两侧点间光滑极小段严格短于折弧”**，保持同调类且缩短乘积 | [Pair.lean](../Lean/BKP/Pair.lean) `Transverse` (L393), `shorter_corner` (L433), `Protected.at_most_one` (L1217), `Family.two_crossings` (L1250)；[PairMetric.lean](../Lean/BKP/PairMetric.lean) `local_upper` (L447), `unit_distance_lt_two` (L1236), `transverse_of_directions` (L1282), `gap_of_charts` (L914) | **重大证明替换 #2**：<br>**全库未构造强凸测地法邻域，也未取光滑极小测地弦**！Lean 在 `tangentCoordinates y` 线性化坐标图中仅利用局部 Lipschitz 上界 `dist z w ≤ K ‖D z - D w‖`（当邻域缩小时 $K\to 1^+$）与欧氏单位向量严格凸性 $\|v \pm w\| < 2$（当 $v,w$ 线性无关），算出距角点同为小度量半径 $t$ 的两侧点满足 `dist z w ≤ κ t < 2t`，再用内在度量定义取**任意**长度 $< 2t$ 的连续路径替换折角，并由普通坐标球内的仿射收缩 `gap_of_charts`（要求 $4t < \delta$）保证奇异同调类不变。 |
| **L990–993 (`lem:once` 第三段)**：当 $a_1=b_2$ 且 $a_2=b_1$ 时，$(a_1\cup b_1)+(a_2\cup b_2)=a+b$，故可同时替换 $(a,b)$；两新圈总长等于 $\ell(a)+\ell(b)$，由 AM-GM 乘积不增，**“在凸法圆盘内各自抹角缩短”**得严格更小乘积 | [Pair.lean](../Lean/BKP/Pair.lean) `am_gm_prod` (L321), `Family.double_replace` (L589), `Family.simultaneous_strict` (L1301) | **证明替换同上**：代数替换 `double_replace`（核对 $\mathbb{F}_2$ 上 $(u_1+v_1)+(u_2+v_2)=u+v$ 生成同一子空间）与 AM-GM 严格对应纸面；抹角同样走切坐标线性化弦上界 `shorter_corner` + `gap_of_charts`，不依赖凸法圆盘。 |
| **L995–1007 (`cor:pair` 前两段)**：亏格 $g\ge 1$ 可定向闭曲面 $b=2g$，定理 1 给出常数；`lem:once` 极小基上模二交形式非退化（附录 B），故行列式在 $\mathbb{F}_2$ 中非零，存在置换使 $\ell(c_i)\ell(c_{\sigma(i)})$ 几何平均受控，抽出一对模二交数为 $1$（从而必相交，再由 `lem:once` 唯一横截相交）且满足乘积界 | [Pair.lean](../Lean/BKP/Pair.lean) `Family.permutation` (L333), `Family.small_pair` (L344), `Family.good_pair` (L1439)；[SurfacePair.lean](../Lean/BKP/SurfacePair.lean) `surface_pair` (L19)；[SurfaceBounds.lean](../Lean/BKP/SurfaceBounds.lean) `bkp_signed_pair` (L68) | **完全对应**：`Family.permutation` 直接在 `ZMod 2` 上展开 `Matrix.det_apply` 反证存在全为 $1$ 的置换项；`small_pair` 对 $\prod_i (\ell_i \ell_{\sigma(i)}) = (\prod_i \ell_i)^2 \le P^2$ 用反证法抽出单对 $\ell_i \ell_{\sigma(i)} \le P^{2/b}$；常数换算在 `SurfaceBounds` 中核验无误。 |
| **L1008–1009 (`cor:pair` 末两句)**：唯一横截交点对整交数贡献单个符号，必要时交换两曲线得 $+1$ | [SingleSignBound.lean](../Lean/BKP/SingleSignBound.lean) `unit_of_ne` (L166)；[SingleSignPair.lean](../Lean/BKP/SingleSignPair.lean) `bkp_unit_pair` (L34) | **局部路线替换（等价）**：如 §1.1 所述，用带状阶跃势差取值 $\{0,1,-1\}$ 加模二约化非零导出 $\pm 1$，再互换 $(c,d)$ 得 $+1$。 |

### 2.2 §7 数学影响评估与英文 LaTeX 修订建议
- **是否影响数学命题？** **不影响**。纸面 `lem:once` 与 `cor:pair` 的陈述与 Lean 的 `Family.good_pair` / `bkp_unit_pair` / `Statement.pair` 完全一致；但按“每项证明在 Lean 中有实质对应”的新交稿条件，纸面第 981、986、992 行调用了**全库未形式化的测地线常微分方程唯一性**与**强凸法圆盘**，且略去了从 `Trace c = Trace d` 到模二同调类相等的一句拓扑说明。
- **最小英文 LaTeX 修订建议（[bkp-expanded.tex](../bkp-expanded.tex) 第 980–993 行）**：
  1. **第 980–981 行**（替换 ODE 唯一性，补齐同迹推出同类）：
     ```latex
     Suppose first that $a$ and $b$ meet non-transversely at some point.
     Then their unit tangents there are collinear.
     By the $C^2$ regularity of squared distance near the diagonal (Lemma~\ref{lem: thick}),
     short minimizing arcs through that point with a given unit direction have a unique germ,
     so connectedness forces $a$ and $b$ to have the same image.
     Since both are simple closed curves of nonzero class, having the same image forces equal mod-two homology classes,
     contradicting linear independence.
     ```
  2. **第 986–988 行与第 992 行**（将“强凸邻域与光滑极小测地段 / 凸法圆盘”改为与 `PairMetric.local_upper` + `gap_of_charts` 一致的切空间线性化坐标缩角）：
     ```latex
     % Lines 986-988:
     In a chart normalized to match the Riemannian metric at $p$, two points at a small
     distance $t$ from $p$ along the two branches have Euclidean separation strictly less than $2t$,
     so they are joined by a short path in a small chart ball of length strictly less than $2t$.
     Replacing the broken corner arc by this path preserves the mod-two homology class and strictly decreases the length product.

     % Line 992:
     Shorten each at a corner inside a small chart ball as above, preserving its homology class.
     ```

---

## 三、附录 B（`app:surface`：曲面的两个模二工具）逐段逆向核对

核对范围：[bkp-expanded.tex](../bkp-expanded.tex) 第 1078–1116 行对照 `Intersection.lean`、`IntersectionFlat.lean`、`IntersectionExchange.lean`、`IntersectionBasis.lean`、`IntersectionSard.lean`、`IntersectionSection.lean`、`IntersectionPolarity.lean`、`IntersectionContours.lean`、`IntersectionSeam.lean`、`CoareaBoundaryZero.lean`、`CoareaBoundaryCut.lean`、`CoareaBoundaryEdge.lean`、`CoareaBoundaryCommon.lean`、`CoareaBoundaryCompare.lean`、`CoareaBoundaryPoles.lean`、`CoareaBoundaryProbes.lean`。

### 3.1 附录 B.1（*A mod-two pairing from curves*，第 1082–1105 行）

1. **局部平直坐标与势增量的同调良定性（L1084–1086）**：
   - *纸面*：沿任意奇异一链细分求局部侧标记增量和，并在奇异三角形上消去得同调泛函 $p_c : H_1(S;\mathbb{F}_2) \to \mathbb{F}_2$。
   - *Lean*（[Intersection.lean](../Lean/BKP/Intersection.lean) `Potential.primitive_exists` L92、`Potential.small_box` L160、`Potential.onHomology`）：不作显式单纯细分，而是对参数区间 $I$ 和参数方形 $I \times I$ 做两次连通集开闭归纳 `PreconnectedSpace.induction₂'` 拼接局部原函数与小矩形四角势差相消。两者在点集拓扑上完全等价。
2. **【重大证明替换 #3】总长极小测地基上矩阵 $B_{ij} = p_{c_i}([c_j])$ 的对称性（L1087–1089）**：
   - *纸面第 1088 行*：*“Two distinct such geodesics meet transversely if they meet. Otherwise local uniqueness of the geodesic with given position and unit tangent would make their images identical, contrary to independence. Their intersections are finite by compactness and isolation. Counting from either direction gives the same parity, so $B$ is symmetric.”*
   - *Lean 实际证明*（[IntersectionBasis.lean](../Lean/BKP/IntersectionBasis.lean) `BasisData.symmetric` L50 $\to$ `geodesic_polygonal` $\to$ [IntersectionExchange.lean](../Lean/BKP/IntersectionExchange.lean) `FlatLoop.exchange_polygons` L156）：
     **Lean 在附录 B.1 对应的模二交形式模块中完全没有使用“测地线唯一性 $\Rightarrow$ 横截有限交点”来证对称性！**（注：`PairMetric` 在模块依赖树上位于 `IntersectionSeam` 的下游，模二主定理根本不导入 `PairMetric`。）相反，Lean 把每条闭测地线切成有限段最短测地弧组成的简单折线圈 `SimplePolygon`（`geodesic_polygonal`），利用第 3 节引理 9（`Segments.Radial` 共极点最短弧径向图：两条弧最多交于一段公共弧）在局部拉直坐标 $(x,y)$ 中把一条分支放成 $y=0$、另一条放成折线 `bend m n x`，逐对配对核验**即便存在相切、公共折线段甚至整圈重合**（`paired_branches`、`shared_branch`），两边修正后的跃变奇偶和仍然逐项相等：`A.functional B.cls = B.functional A.cls`！
   - *数学影响评估*：结论不仅完全不变，而且 Lean 证出的是更一般、无需 $d^2 \in C^2$ 的对称性定理（对任意分段极小简单折线圈对称）。按作者新交稿标准，纸面第 1088 行是目前与 Lean 实际依赖图偏离最明显的一处（纸面把 §7 才建立的对角正则/测地唯一性提前借到了附录 B.1）。
3. **任意线性泛函的实线丛截面实现、避开基点与双向计数（L1090–1105）**：
   - *纸面 L1091–1094*：由局部势奇偶转移粘成实线丛，单位分解取光滑截面，在每个坐标鼓包上加 $+ t \phi^2$ 并对有限条光滑测试圆用 Sard 定理选正则值 $t$，同时避开有限个基点处的比值。
   - *Lean*（[IntersectionSection.lean](../Lean/BKP/IntersectionSection.lean) `Signed.adjust` L99 用等价符号 $- a \cdot b^2$；[IntersectionSard.lean](../Lean/BKP/IntersectionSard.lean) `regular_parameters`；[IntersectionPolarity.lean](../Lean/BKP/IntersectionPolarity.lean) `marked_section` L190；[IntersectionSeam.lean](../Lean/BKP/IntersectionSeam.lean) `marked_section` L176）：**完全对应**。值得一提的是 Lean 避开基点的实现技巧极为精巧：直接把每个基点当作**常值光滑曲线** `ℝ → M` 并入测试曲线族 `G : κ ⊕ κ → ℝ → M`（`IntersectionPolarity.lean` L196），因常曲线导数为 $0$，正则性条件 `mvfderiv ≠ 0` 自动禁止零点集落入任何基点，与纸面“避开有限个指定点处的商值”在数学上一步等价。
   - *纸面 L1095–1099*：零点集 $Z$ 为有限条不交光滑嵌入圆，沿每条测试圆 $d$ 截面在单零点变号并在换图处拾取转移号，故 $\lambda([d]) = \#(d \cap Z) \bmod 2 = p_Z([d])$。
   - *Lean*（[IntersectionPolarity.lean](../Lean/BKP/IntersectionPolarity.lean) `calibrated` L91、`Marked.count` L173；[IntersectionContours.lean](../Lean/BKP/IntersectionContours.lean) `Contours.of_charts`、`Marked.straddles` L117、`Marked.eval` L164）：先用局部校准势 `A.value i x - bit(s.f i x)`（在 $Z$ 外局部常值、过 $d$ 的单零点跳变 $1$）证出 $\lambda([d]) = \#(\mathrm{range}\, d \cap Z) \bmod 2$；再对 $Z$ 的每个连通分支圆 $Z_m$，用 Tietze 延拓与极值点导数为零定理（Fermat 定理排除了横截测试圆 $d$ 留在单侧 $\{g\ge 0\}$ 或 $\{g\le 0\}$ 的可能）证出每次横截交点恰贡献一次跨侧 `Crosses`，从而 $\sum_m p_{Z_m}([d]) = \#(\mathrm{range}\, d \cap Z) \bmod 2$。无需在 $d$ 上显式选取换图分点，完全严密。

### 3.2 附录 B.2（*The total projected boundary*，第 1107–1116 行）

1. **无极点穿孔域的逐次光滑切除与公共边界弧相消（L1108–1114）**：
   - *纸面 L1111–1113*：取有限个小坐标球覆盖 $\overline{U}$，逐个在球内用光滑截断函数之正正则水平切去闭集，每次落在单个可缩球内的边界差在 $S$ 上同调为零；**“在交点处切开新旧边界圆，公共弧在模二同调中相消；即便参数化不同，亦可通过细分与固定端点同伦相消”**。
   - *Lean*（[CoareaBoundaryCut.lean](../Lean/BKP/CoareaBoundaryCut.lean) `Tame.cut`；[CoareaBoundaryEdge.lean](../Lean/BKP/CoareaBoundaryEdge.lean) `edge_reparam` L24、`Clean.edge_eq` L67；[CoareaBoundaryCommon.lean](../Lean/BKP/CoareaBoundaryCommon.lean) `Shared.matching` L132；[CoareaBoundaryCompare.lean](../Lean/BKP/CoareaBoundaryCompare.lean) `forget_injective` L76、`cut_total` L98；[CoareaBoundaryZero.lean](../Lean/BKP/CoareaBoundaryZero.lean) `total_zero`）：
     - **细微机制澄清**：因为连续投影 $\rho : K \to S$ 未必单射，**切分与重参数化比较必须在投影前的源空间 $M$ 上进行**！Lean 的 `Clean.edge_eq` 正是利用源弧 $a, b : C(I, M)$ 的单射性与紧区间到 Hausdorff 空间的闭嵌入性质，直接得到连续双射 $u = b^{-1} \circ a : I \to I$（将 $\{0,1\}$ 映为 $\{0,1\}$），然后对投影后的边 $p = \rho \circ a, q = \rho \circ b$ 构造**无需任何细分**的单一凸组合参数同伦 $H(r,t) = q((1-r)u(t) + r t)$（剖为两个奇异三角形 `A, B`；若反向则复合 `Matches.edge_eq`），并在商掉可缩球像 $V$ 内路径的商空间 `forgetAway 𝔽 V`（由 `NullOn V` 证明 `forget_injective` 单射）中成对抵消。
2. **【证明替换 #4】含有限个排除极点时的挖孔归纳与单纬线探测（L1115–1116）**：
   - *纸面 L1115*：*“Around each excluded point inside the region remove a small disk, with pairwise disjoint closures contained in the region. Apply the preceding result to the remainder... Their individual classes are independent of the disks, as is seen by removing a still smaller common disk and applying the result to the two intervening regions. For the radial projection a single latitude therefore determines each local class.”*
   - *Lean*（[CoareaBoundaryPoles.lean](../Lean/BKP/CoareaBoundaryPoles.lean) `small_hole` L56、`total_poles` L78、`reference_exists` L134；[CoareaBoundaryProbes.lean](../Lean/BKP/CoareaBoundaryProbes.lean) `Probe` L26、`total_probes` L66、`tree_rims_sum` L128）：
     - Lean **没有**同时挖去两两闭包不交的度量圆盘，而是对域内极点集合做**每次剥离一个极点 $p_i$** 的有限集归纳（`total_poles`）：预先为每个极点固定一个仅含该极点的参考驯顺域 `Reference p i`（如在封帽曲面上直接取由单条实际纬线围成的帽内邻域 `Probe`，各极点参考域甚至不必两两不交，见 `CoareaBoundaryProbes` 文件头注释），在开交集 $U \cap U_{\mathrm{ref},i}$ 内用光滑鼓包函数挖出一个极小正则子水平孔 $V$（`small_hole`），对夹层 $U_{\mathrm{ref},i} \cap V$ 用无极点定理 `total_zero` 识别小孔边界类等于固定参考类，再对剩余域 $U \cap V$ 用归纳假设！因此所有分区树分支直接共用同一批纬线探测圈 `Probe`（`tree_rims_sum`），无需随树区域缩小而重新协调各极点的圆盘半径。
   - *数学影响评估*：完全等价，且 Lean 的逐点归纳 + 固定 `Probe` 比纸面“同时取不交小圆盘”更精简。

### 3.3 附录 B 英文 LaTeX 修订建议
1. **附录 B.1 第 1087–1089 行**（消除对测地线 ODE 唯一性与有限横截交点的跨节依赖，对齐 `IntersectionBasis.symmetric` + `FlatLoop.exchange_polygons`）：
   ```latex
   Let $c_1,\dots,c_b$ be a mod-two basis of minimum total length, hence simple closed geodesics by Lemma~\ref{lem: simple}.
   Decompose each $c_i$ into finitely many short minimizing arcs.
   By Lemma~\ref{lem: segments}, any two short minimizing arcs either meet transversely at a single interior point,
   meet only at endpoints, or share a single subarc; in common radial normal coordinates around each shared piece
   or crossing, direct comparison of the local side jumps shows that $p_{c_i}([c_j]) = p_{c_j}([c_i])$,
   so the matrix $B_{ij}:=p_{c_i}([c_j])$ is symmetric.
   ```
2. **附录 B.2 第 1113 行**（指明在源圆上切分并用参数同伦，无需细分）：
   ```latex
   Split the old and new boundary circles in the domain at the crossings.
   Any common source arc is a homeomorphic reparametrization of the same embedded segment, so its $\rho$-images
   cancel in mod-two homology by linear homotopy of the parameter with endpoints fixed (reversing orientation if needed).
   ```

---

## 四、附录 C（`app:free`：无三角剖分整同调自由性）逐段逆向核对

核对范围：[bkp-expanded.tex](../bkp-expanded.tex) 第 1117–1174 行对照 `IntersectionTwoMatrix.lean`、`IntersectionTwoLevels.lean`、`IntersectionTwoLayers.lean`、`IntersectionTwoEnds.lean`、`IntersectionTwoPatches.lean`、`IntersectionTwoPrimitive.lean`、`IntersectionTwoFactor.lean`、`IntersectionReduction.lean`、`IntersectionLift.lean`、`IntersectionFreeRank.lean`、`IntersectionFree.lean`、`Surface.lean`。

### 4.1 逐小节路线对照

1. **附录 C.1（*An elementary relation module*，L1121–1130）**：
   - 对照 [IntersectionTwoMatrix.lean](../Lean/BKP/IntersectionTwoMatrix.lean) `Mosaic.adjust`（第 52 行）、`Mosaic.adjust_pair`（第 95 行）、`Signed.twice`（第 229 行）、`Signed.quotient`（第 237 行）：**逐行完全一致**（包括反对称矩阵 $A_{ab}=\pm 1$、逐列将偶度顶点投到支撑外使 $w\equiv u \pmod 2$ 且 $2u = A^{\mathsf T} w$）。
2. **附录 C.2（*The relations from a closed cover*，L1131–1150）——【证明替换 #5：紧空间开闭分离 vs 其它水平集交点剖分】**：
   - 对照 [IntersectionTwoLevels.lean](../Lean/BKP/IntersectionTwoLevels.lean)（有限族同时横截 Sard 选参）、[IntersectionTwoLayers.lean](../Lean/BKP/IntersectionTwoLayers.lean)（$K_i$ 首次命中分层、三块交点有限集 $T$ 与单侧横截弧端局部自由分支）、[IntersectionTwoEnds.lean](../Lean/BKP/IntersectionTwoEnds.lean) `clopen_marks`（第 87 行）与 `edge_labels`（第 157 行）、[IntersectionTwoPatches.lean](../Lean/BKP/IntersectionTwoPatches.lean)。
   - **纸面与 Lean 的具体差异（L1139–1140）**：
     - *纸面第 1139–1140 行*：为在两层交集 $Z_{ij} = K_i \cap K_j$ 上赋予局部常值标签 $\lambda_{ij}$ 使每类至多含 $T$ 中两点，纸面给出的理由是：*“For example, subdivide the level circle at all crossings with the other levels. On the open arcs the remaining inequalities have constant truth values. This yields finitely many components, which may be labeled separately.”*
     - *纸面自身正确性*：该论证在数学上成立（因 $L_i$ 与所有其余 $L_m$ 两两横截故交点有限，删去全部 $\bigcup_{m\ne i}(L_i \cap L_m)$ 后余有限条开弧及整圆，其上所有 $f_m \ge t_m$ 真值恒定，故 $Z_{ij}$ 确有有限个连通分支）。
     - *Lean 实际证明*：`IntersectionTwoEnds.clopen_marks` **根本没有用其它水平线 $L_m$ 去切分 $L_i$，也没有证明 $Z_{ij}$ 只有有限个连通分支**（参见 [整同调无挠.md](../Lean/整同调无挠.md) 第 68 行明文说明）！相反，Lean 直接利用紧 Hausdorff 空间 $Z_{ij}$ 中“连通分支等于一切含该点的开闭集之交”（`connectedComponent_eq_iInter_isClopen`），对落在不同连通分支中的有限对三块交点 $(x,y) \in (T \cap Z_{ij})^2$ 各取一个分离它们的开闭集 $U_{x,y} \subseteq Z_{ij}$，令标签为布尔特征集 $g(z) := \{(x,y) : z \in U_{x,y}\}$。这样既自动局部常值、值域有限，又保证同一标签纤维若含 $T$ 中点则必落入 $Z_{ij}$ 的同一连通分支（至多是一条紧嵌入弧的两个端点）。
3. **附录 C.3（*Recovering cycles*，L1151–1166）——【证明替换 #6：平凡平方零扩张环与方形连通归纳 vs 奇异三角形细分】**：
   - *纸面 L1158–1161*：沿奇异边的细分求局部势增量（由公共加细知良定），再将奇异三角形定义域细分为落入各开邻域的小三角形，内部边相消、小三角形上为零，从而得到 $J : B \to Q$；随后在闭一链上比较 $c - \pi J(c)$ 的局部原函数。
   - *Lean*（[IntersectionTwoPrimitive.lean](../Lean/BKP/IntersectionTwoPrimitive.lean) 第 74–89 行；[IntersectionTwoFactor.lean](../Lean/BKP/IntersectionTwoFactor.lean) `Mosaic.zero_on_cycles` L103、`Mosaic.factor` L156）：Lean 把加法阿贝尔群 $Q = \text{`D.Labels g`}$ 嵌入**平凡平方零扩张交换环** `TrivSqZeroExt ℤ (D.Labels g)`，直接复用 `Potential.onChains`（内部用 $I$ 与 $I\times I$ 上的连通归纳 `PreconnectedSpace.induction₂'` 代替一切边公共加细与三角形单纯细分），再用一维区间连通归纳 `path_local` 证出闭链上 $c = \pi(J(c))$。数学命题完全等价。
4. **附录 C.4（*Lifting the tests*，L1167–1174）——【证明替换 #7：一步回代消挠 vs 诺特链稳定化先消二挠 + 有限生成来源】**：
   - 对照 [IntersectionReduction.lean](../Lean/BKP/IntersectionReduction.lean) `reduce_surjective`（第 87 行，泛系数满射 $H_1(S;\mathbb{Z})/2H_1(S;\mathbb{Z}) \cong H_1(S;\mathbb{F}_2)$）、[IntersectionLift.lean](../Lean/BKP/IntersectionLift.lean) `lift_mod_two`（第 52 行）与 `two_torsion_free`（第 121 行）、[IntersectionFreeRank.lean](../Lean/BKP/IntersectionFreeRank.lean) `free_of_no_torsion`（第 34 行）、[IntersectionFree.lean](../Lean/BKP/IntersectionFree.lean) `surface_torsion_free`（第 37 行）与 `surface_H1_free`（第 50 行）、[Surface.lean](../Lean/BKP/Surface.lean) `surface_H1_finite`（第 37 行）。
   - **两处核查细节**：
     1. *挠元归零的最后一步（L1171）*：纸面写 *“Hence $\rho z=0$ and $z=2w$ for a torsion class $w$. The first part gives $2w=0$, as desired.”*（即：既然 $nz=0\ (n\ne 0)$，写成 $z=2w$ 后仍有 $(2n)w=0$ 故 $w$ 自身也是挠元，对 $w$ 应用前半段“一切挠元二倍为零”立得 $2w=0$，即 $z=0$——此步**甚至不需要** $H_1(S;\mathbb{Z})$ 有限生成！）。而 Lean 在 `IntersectionFree.surface_torsion_free` 中采取了另一顺序：先在 `IntersectionLift.two_torsion_free` 中单独利用 `Module.Finite ℤ (H1 ℤ M)` 的诺特升链性质（令 $\ker(2^m \cdot \mathrm{id})$ 稳定，把满足 $2z=0$ 的元反复对半写成 $z = 2^m w_m$ 推出 $z=0$），再把 C.1–C.3 得到的 `surface_torsion_twice : 2 • z = 0` 喂给 `two_torsion_free` 得 $z=0$。两种收口皆严密无误（且最后由无挠导出自由模 `free_of_no_torsion` 反正仍需 `surface_H1_finite ℤ`）。
     2. *有限生成的来源（L1173）*：纸面写 *“Since $S$ is compact and locally contractible, $H_1(S;\Z)$ is finitely generated”*；Lean 对应 `Surface.surface_H1_finite ℤ`（调用 `Represent.finite_H1`：紧内在度量空间若小度量球内闭路同调为零 `local_null_ball ℤ`，则有限细网上的短边回路张成整个 $H_1(S;\mathbb{Z})$），完全覆盖，无需三角剖分。

### 4.2 附录 C 英文 LaTeX 修订建议
若希望附录 C.2 第 1139–1140 行与 Lean 的 `IntersectionTwoEnds.clopen_marks` 严格同构（避免提及未在代码中实现的“按其余水平线交点细分圆周”），可做如下两句微调：
```latex
% Replace lines 1139-1140 in Appendix C.2:
In particular we can assign locally constant labels $\lambda_{ij}$ on $Z_{ij}$ so that each label contains at most two points of $T$:
since $Z_{ij}$ is compact Hausdorff and $T\cap Z_{ij}$ is finite, any two points of $T\cap Z_{ij}$ lying in distinct
connected components of $Z_{ij}$ are separated by a clopen subset of $Z_{ij}$, and intersecting these finitely many
clopen separators gives a finite locally constant labeling whose fibers meet $T$ only within single components of $Z_{ij}$.
```

---

## 五、全库真实未覆盖或被绕开的纸面辅助断言汇总清单

为杜绝“主定理成立即推定所有辅助论述皆已形式化”的盲区，下表汇总了通读 35 页 [bkp-expanded.tex](../bkp-expanded.tex) 与 `Lean/BKP/` 全部 320 个模块后，纸面出现但 Lean **并未按字面形式化（而是刻意绕开或仅保留未实例化接口）** 的全部辅助项：

| 纸面位置 | 纸面辅助断言 / 机制 | Lean 代码库真实状态 | 是否影响主定理 / 推论语义？ |
| :--- | :--- | :--- | :--- |
| §7 L981；附录 B.1 L1088 | **经典联络测地线微分方程 $\nabla_{\dot\gamma}\dot\gamma = 0$ 的初值唯一性** | [PairMetric.lean](../Lean/BKP/PairMetric.lean) 定义了抽象结构 `ChartEquation`（L327）及 `germ_law_of_equation`（L616），但**全库未从 `[IsRiemannianManifold]` 实例化该结构**（[README.md](../Lean/README.md) L21 亦注明“显式联络方程仍需另译”）。§7 实际走 `Diagonal.diagonal_C2` 的 $d^2$ 变分正规形；附录 B.1 实际走折线共径向图交换 `exchange_polygons`。 | **否**（`ClosedGeodesic` 采用常速局部距离极小定义，与联络测地线在光滑黎曼流形上等价，但等价性本身未在 Lean 内另证）。 |
| §4 L377, L521；§7 L986, L992 | **强凸测地法圆盘 / 指数映射法邻域（strongly convex normal disks）** | **全库未构造指数映射或强凸测地邻域**。同调局部平凡性由普通坐标图欧氏球内仿射收缩（`Local.local_null_ball` / `gap_of_charts`）提供；角点严格缩短由切空间线性化坐标弦长上界（`PairMetric.local_upper` + `shorter_corner`）提供；短弧能量校准由 `Diagonal` 直接对度量张量做第一变分完成。 | **否**（所有用到强凸圆盘的几何结论均已由线性化坐标图严格替代）。 |
| §3 L374, §4 L394；§5 L568；§6 L716, L912 | **有限单纯三角剖分、带边穿孔曲面基本二链、欧拉示性数 $\chi(X)=2-b$ 与闭曲面分类** | **全库零三角剖分、零曲面分类**。$H_1$ 有限生成由紧度量细网 `Represent.finite_H1` 证明；切开封帽秩恒等式 $q+l+2k=b$ 由附录 A 的纯奇异一链跳跃秩 `SeamRank.Common.rank` / `CapApplied.reduced_rank` 证明；穿孔曲面边界总和为零由附录 B.2 的光滑截断逐次切除 `CoareaBoundaryZero` / `CoareaPolarZero` 证明。注：正文第 5、6 节保留三角剖分/欧拉示性数作直观快速证明的同时，已在附录 A、B.2、C 给出了与 Lean 一致的无三角剖分证明。 | **否**（仅 §1 与 `cor:pair` 中把可定向闭曲面的“genus $g$”定义为 $2g = \dim_{\mathbb{F}_2} H_1(S;\mathbb{F}_2)$ 属标准拓扑不变量约定，已在 `Statement.pair` 类型签名中显式写出 `betti (ZMod 2) M = 2 * g`）。 |
| 附录 C.2 L1140 | **用其余水平圆交点细分 $L_i$ 得 $Z_{ij}$ 的有限连通分支分解** | 未证 $Z_{ij}$ 连通分支有限；[IntersectionTwoEnds.lean](../Lean/BKP/IntersectionTwoEnds.lean) `clopen_marks` 直接用紧 Hausdorff 空间开闭集分离有限集 $T \cap Z_{ij}$。 | **否**（可按 §4.2 一句替换做到完全对齐）。 |

---

## 六、逆向审读总结判定

1. **实质覆盖度**：在 [bkp-expanded.tex](../bkp-expanded.tex) 的 §7、附录 B 与附录 C 中，**不存在任何导致数学结论变弱、漏证或暗藏未填假设的缺口**。新增的 `SingleSign*`（精确 $+1$ 整交数）、`Simplex*`（与 Mathlib `singularHomologyFunctor` 的自然同构及闭路类逐一对应）和 `Statement`（免预设 `MetricSpace`、内置经典 Gram 行列式面积积分公式的顶层主定理与单交定理）均由真实无公理代码完整证出。
2. **必须知悉的证明路线替换（共 4 处重要替换 + 3 处技术微差）**：
   - **最重要两处**位于 **附录 B.1 第 1088 行**（纸面借用测地 ODE 唯一性横截有限交点证对称性 $\leftrightarrow$ Lean 用引理 9 共径向图允许相切与重合弧直接证折线交数对称 `FlatLoop.exchange_polygons`）和 **§7 引理 23 第 981、986、992 行**（纸面借用测地 ODE 唯一性与强凸法圆盘 $\leftrightarrow$ Lean 用 $d^2 \in C^2$ 变分正规形 + 同迹同类连通归纳 `Protected.trace_class` + 切空间线性化坐标弦长缩角 `local_upper`/`shorter_corner`）。
   - **其余替换**（附录 B.2 的源弧闭嵌入重参数化同伦与单极点逐次挖孔 `Probe`、附录 C.2 的紧空间开闭集分离 `clopen_marks`、附录 C.3 的平方零扩张环连通归纳、附录 C.4 的诺特升链消二挠、`SingleSignBound` 的带状阶跃差界）均为局部技术实现优化。
3. **交稿修订建议**：仅需采纳本报告 §1.3、§2.2、§3.3、§4.2 中给出的 **5 处几行规模的英文 LaTeX 微调**（合计改动不足 25 行），即可使 35 页论文的每一处关键论证机制与 Lean 源码实现达到严格的一一对应。
