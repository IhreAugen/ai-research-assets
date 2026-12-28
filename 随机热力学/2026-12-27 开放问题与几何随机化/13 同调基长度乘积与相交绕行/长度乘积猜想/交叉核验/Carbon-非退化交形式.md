# 模二非退化交形式新证明的独立复核

## 一、总体判定、传统几何意义与无定向核查

本次审阅覆盖 [bkp-expanded.tex](../bkp-expanded.tex) 及 [Germ.lean](../Lean/BKP/Germ.lean)、[Singular.lean](../Lean/BKP/Singular.lean)、[Intersection.lean](../Lean/BKP/Intersection.lean)、[IntersectionBasis.lean](../Lean/BKP/IntersectionBasis.lean)、[IntersectionSard.lean](../Lean/BKP/IntersectionSard.lean)、[IntersectionSection.lean](../Lean/BKP/IntersectionSection.lean)、[IntersectionPolarity.lean](../Lean/BKP/IntersectionPolarity.lean)、[IntersectionContours.lean](../Lean/BKP/IntersectionContours.lean)、[IntersectionSeam.lean](../Lean/BKP/IntersectionSeam.lean)、[ActualSeam.lean](../Lean/BKP/ActualSeam.lean)。在已读模块内部**未发现数学漏洞、偷渡公设或循环依赖**。

该证明在微分拓扑上严格对应**平坦实线丛的第一 Stiefel–Whitney 类对偶构造**：
1. 任意模二同调泛函 $L \in H_1(M;\mathbb F_2)^* \cong H^1(M;\mathbb F_2)$ 先经域 $\mathbb F_2$ 上的线性延拓（`LinearMap.exists_extend`）升为奇异一上闭链 $E$，再在小邻域 $U_i$ 内积分为局部原函数 $f_i$（`Germ.atlas`）。
2. 交叠区上的局部常值差 $c_{ij} = f_i - f_j \in \mathbb F_2$ 经 $(-1)^{c_{ij}}$（`Potential.transition`）变为结构群 $\{\pm 1\}$ 的实线丛 $\mathcal L_L$ 的 Čech 转移函数；`Potential.Signed` 即 $\mathcal L_L$ 的光滑整体截面 $s$，其正则零集 $Z(s) = s^{-1}(0)$ 即 $L$ 的 Poincaré 对偶一维闭链。
3. **非定向情形绝未偷用定向**：若试图用全局实标量函数 $M \to \mathbb R$ 的零水平集实现泛函，其零集恒双侧且为零同调边界，无法在 $\mathbb RP^2$ 等不可定向曲面上表示与单侧圈配对为 $1$ 的泛函。改用扭曲 $\{\pm 1\}$-线丛截面后，绕单侧圈一周时 `transition` 允许翻转符号，零集本身即可为单侧闭曲线（如 $\mathbb RP^1 \subset \mathbb RP^2$）。代码中 `surfaceDuality`、`surfaceForm_nondegenerate` 与 `surfaceForm_seam` 全程不含 `SurfaceOrientable M` 假设（定向仅在 `alternating` 与 `oriented_count` 消去自交时显式引入），`zero_charts` 亦仅在单张标架 `A.U i` 内部截取局部子浸没弧段拼成无定向拓扑圆族 `Contours`。

---

## 二、关键反例尝试与未攻破的数学原因

针对该路线最易出错的六个环节，逐一进行反例攻击，验证其封闭机制如下：

1. **攻击 1：`LinearMap.exists_extend` 引入处处不连续的野生零维上边缘**
   - *企图*：代数延拓 $E : \mathrm{ChainsMod}\,\mathbb F_2\,M \to \mathbb F_2$ 可混入任意不连续函数 $g : M \to \mathbb F_2$ 的边缘 $\delta^0 g$，使 `Germ.local_val` 产出的局部原函数 $f_i(y)$ 在每张图内处处不连续，无法求微或取左右极限。
   - *防御原因*：首先在 `Germ.Atlas.shifts` 中，同一点附近用同一局部路径比较两张图时 $f_i(y) - f_j(y) = f_i(x) - f_j(x)$，野生项 $g(y)$ 在**两图之差**中精确对消，故 `transition i j` 在 $U_i \cap U_j$ 上严格局部常值（从而 $C^\infty$）。其次在 `IntersectionPolarity` 求值时，代码构造全局校准函数 `s.ref x = A.value i₀ x - bit (s.f i₀ x)` 并作零维平移 `s.calibrated = A.shift s.ref`：一方面平移不改变任何闭路上的泛函积分（`shift_loop`）且在所有点（**含零集 $s.\mathrm{zeros}$ 上的不连续点**）逐点保持 `Potential.shifts` 恒等式；另一方面在 $s.\mathrm{zeros}$ 之外由 `Signed.corrected` 强制将势值替换为分段光滑标量符号 `bit (s.f i x)`，而 `Intersection.follow_jump` 允许交点当点处的势值任意（吸收进阶跃常数 $k$），彻底隔离了代数延拓的非连续性。

2. **攻击 2：跨图扰动在标架边界 $\partial U_{\mathrm{index}}$ 处失滑，或鼓包零点导数非零**
   - *企图*：(a) `Signed.adjust` 中 `A.transition i B.index y` 在 $U_{\mathrm{index}}$ 外无几何意义，可能污染其他图 `U i` 上的光滑性；(b) `exists_contMDiff_support_eq` 未假定鼓包 $b \ge 0$，若 $b(x)=0$ 处 $db(x)\ne 0$，扰动会破坏前序已建立的横截性；(c) 归纳起点零截面 $s_0 \equiv 0$（或 $M = S^2, L = 0$）使商 $s_0 / b^2 \equiv 0$ 处处临界。
   - *防御原因*：(a) `Bump.supported` 要求**闭支集** $\mathrm{tsupport}\,b \subseteq U_{\mathrm{index}}$；对 $x \notin U_{\mathrm{index}}$，$b$ 在 $x$ 的整块开邻域内恒为零，直接屏蔽了无效转移函数；对 $x \in U_i \cap U_{\mathrm{index}}$，`locally_constant` 使转移函数在 $x$ 邻域内为常数。(b) 扰动项采用**鼓包平方** $a b^2$（`Transversal.unchanged`），由莱布尼茨律在 $b(x)=0$ 处无需 $db(x)=0$ 即有 $d(b^2)(x)=0$，一阶微分与零集在 $\{b=0\}$ 上毫发无损。(c) 当 $f \equiv 0$ 时，$0/b^2 \equiv 0$ 的唯一临界值为 $a=0$，对一切 $a \ne 0$ 均空真满足正则条件，`pick` 自动选出 $a \ne 0$ 使 $-a b^2$ 在 $\{b\ne 0\}$ 上无零点（在 $S^2$ 上最终给出空零集 $K=\emptyset$、`Contours` 圆数为 $0$）。

3. **攻击 3：参数端点 $t \in \{0,1\}$ 接缝漏计/重计与测试圈驻点 $\dot c(t_0)=0$**
   - *企图*：(a) 测试圈 $c$ 在基点 $t=0,1$ 处命中 $s.\mathrm{zeros}$ 引发双侧导数断裂；(b) `TestLoop` 仅要求周期展开处处可微（未要求速度非零），若在某处或某 Cantor 集上 $\dot c(t)=0$，链式法则导数必为零，破坏 `bit_flip`；(c) 反方向零集圆 `D.p j` 的自身基点 `D.base j` 恰好落在测试圈 $c$ 上。
   - *防御原因*：(a) `marked_section` 巧妙地将每个基点 `c_j.base` 作为**常值曲线**（右直和项 `.inr j`）并入可数族 $G$；常曲线的微分恒为零，绝不可能满足 `Regular`，故正则值选择自动保证 `c_j.base ∉ s.zeros`，使 $c_j$ 的所有交点严格落在开区间 $(0,1)$ 内。(b) 在 $\dot c(t_0)=0$ 处，$((f/b^2)\circ \mathrm{run}\,c)'(t_0)=0$，一维 Sard 定理（`Ball.ae_regularOn`，对仅逐点可微函数亦成立）已将该点函数值排入零测例外集，故 $s.\mathrm{zeros}$ 自动避开 $c$ 的一切驻点。(c) 对 `D.p j` 基点落在 $c$ 上的情形（$j=0$），`Intersection.Sides.crosses_of_straddles` 以 `incoming 0 = 1` 拼接 $1^-$ 入射支与 $0^+$ 出射支，结合 `Set.InjOn (D.p j) (Iio 1)` 在 $[0,1)$ 上单射计数，精确计入 $t=0$ 一次并排除 $t=1$。

4. **攻击 4：零集圆 `Contours` 仅为连续简单闭路，反向无法求导读出横截奇偶**
   - *企图*：`Contours` 未携带 `D.p j` 的切向量，且 `surfaceForm_test` 允许测试圈配备任意拓扑侧标记 `S : Sides`（无光滑结构），从 `D.p j` 穿过 $c$ 的方向读交数似乎缺少微分横截条件。
   - *防御原因*：`Marked.straddles` 仅利用**沿测试圈 $c$** 的非零导数 $(s.f_i \circ \mathrm{run}\,c)'(v) \ne 0$（极值导数为零的反证），先由 Tietze 延拓（`extend_local`）把局部标架函数延拓为全局连续函数 $g$，证明 $c$ 在交点任意小邻域内兼取 $g<0$ 与 $g>0$；随后 `level_nearby` 将高低两点分别微推入 $c$ 的两个局部连通侧并用介值定理在**两侧**各找出 $g=0$ 点；最后由不交紧圆族的局部唯一性（`Contours.near`）与紧参数传递（`transfer`）反证 `D.p j` 不可能从同侧进出。全程无需对 `D.p j` 求导，双向均交汇于有限几何交集 `(range c.path ∩ s.zeros).ncard` 的奇偶性。

---

## 三、定义对照细节与未读上游边界

仅有三处接口与边界特征需在全局整合时留意（均非证明错误）：

1. **`TestLoop` 与带折角分段光滑单圈的接口差异**：[IntersectionSeam.lean](../Lean/BKP/IntersectionSeam.lean) 中 `TestLoop.diff` 要求 $1$-周期延拓 `Rounding.run path` 在**全体实数 $\mathbb R$**（含整数接缝点）上逐点可微。光滑缝 `Seam.Loop` 与闭测地线（经 `run_mdiff`）均满足此条件；但带真折角的分段光滑闭路（如原稿 §3 树胞腔边界 $\partial U_e$）在角点不可微，不能直接代入 `surfaceForm_test`（折线测地单圈在 [IntersectionBasis.lean](../Lean/BKP/IntersectionBasis.lean) 中系走另一分支 `GeodesicBasis.row`）。
2. **`Contours` 的正则性层级与不依赖连通性的优势**：`exists_contours` 给出的对偶代表元是拓扑简单闭路族（`Contours` 丢弃了 `Coarea.regular_patch` 原本具备的局部光滑参数化），这对同调交数与切开秩已完全足够；同时 `surfaceForm` 与 `surfaceForm_nondegenerate` 仅要求 `[Nonempty M]` 而**不要求 `[ConnectedSpace M]`**，可直接作用于尚未证明连通性的封帽闭曲面 $Y$，消除了切开封帽步骤的后顾之忧。
3. **对未读上游模块的无循环边界**：本组文件调用了范围外的四项上游输入——`local_null_ball`（`BKP.Local`）、简单闭测地线基存在性 `geodesic_basis` 与折线交换律 `exchange_polygons`（`BKP.IntersectionOrient`）、局部正则水平片与紧一维流形圆分解 `Coarea.regular_patch` / `Line.Charts.circles`（`BKP.LevelArcs`）、以及管带与切开正交代数（`BKP.TubeSides` / `BKP.SeamBlocks`）。注意 `GeodesicBasis.realizes` 依赖了 `B.symmetric`（从而依赖 `exchange_polygons`；若仅证非退化，用转置映射 `B.form.flip` 的满射性甚至可绕开对称性）。由于原稿中简单测地线基存在性仅靠单圈长度极小化与向量空间一维商空间替换（`lem:min`、`lem:halves`）建立，且模块导入有向无环（`IntersectionContours` 位于 `ActualSeam` 上游），整体不存在对非退化性的隐性回环。
