# Sard 例外集、几何退化检验与 `MovingArcs` 最简局部路线

本报告仅依据 [bkp-expanded.tex](../bkp-expanded.tex)、[Lean/README.md](../Lean/README.md) 及 [Lean/BKP](../Lean/BKP/) 下的 [SardPlane.lean](../Lean/BKP/SardPlane.lean)、[SardSurface.lean](../Lean/BKP/SardSurface.lean)、[SardTree.lean](../Lean/BKP/SardTree.lean)、[SmoothCoarea.lean](../Lean/BKP/SmoothCoarea.lean)、[CoareaSmooth.lean](../Lean/BKP/CoareaSmooth.lean)、[CoareaUses.lean](../Lean/BKP/CoareaUses.lean)、[Tree.lean](../Lean/BKP/Tree.lean)、[RegularBall.lean](../Lean/BKP/RegularBall.lean) 撰写，不重复既有报告结论。

---

## 一、新 Sard 例外集与 `InPosition` 的反例检验

1. **新发现的接口反例：`SmoothCoarea.local_of_smooth` 漏掉权函数在 `Fᶜ` 上的连续性**\
   - **定位**：[SmoothCoarea.lean](../Lean/BKP/SmoothCoarea.lean) `InPosition`（105 行）、`smooth_in_position`（116 行）、`local_of_smooth`（137 行），对照原稿 §3 开头 *"a positive continuous weight $w$ on $Y\setminus F$"*。\
   - **反例构造**：`local_of_smooth` 对 `w : M → ℝ` 仅假设 `(hw : Measurable w)`、`(hn : ∀ᵐ x ∂areaMeasure M, 0 ≤ w x)` 与 `(hi : Integrable w (areaMeasure M))`，且 `smooth_in_position`（128 行）在拆解 `Sard.one_good` 时丢弃了第三项 `ν {f_i = y} < ⊤`，使得传入 `hm` 的 `InPosition F f R c s t` 完全不含 `w`。固定满足 `InPosition` 且在 $j=0$ 层有非空正则边界圆 $C(0)=\{g_1 = t R_0\}$（$g_i := \mathrm{moved}\ f\ c\ s\ i$）的参数，定义
     $$w(x) := \begin{cases} 2 & (\text{或 } n),\quad x \in \bigcup_{n=1}^\infty \{z \in M : g_1(z) = t R_0 - \tfrac{1}{n}\}, \\ 1, & \text{其余点}. \end{cases}$$
     因可数族光滑一维圆的二维 `areaMeasure M` 为零，$w$ Borel 可测、处处有界（$1 \le w \le 2$）且面积可积，满足 `local_of_smooth` 全部前提；但在 $\delta = 0$ 处带权周长 $P(0) = \mu_H^1(C(0)) > 0$，沿 $\delta_n = \frac{1}{n} \downarrow 0$ 却有 $P(\delta_n) \to 2 P(0) \neq P(0)$（取 $w=n$ 时发散到 $+\infty$），违反 `MovingArcs.perimeter_tendsto`，故 `hm` 要求的 `Nonempty (MovingArcs ...)` 为假。\
   - **修复**：这并非原稿反例，而是 `local_of_smooth` 漏译了原稿前提 `ContinuousOn w (F : Set M)ᶜ`（注意仅补 `LocallyBounded` 仍挡不住上述 $1$ 与 $2$ 跳变的反例，必须要求在 `Fᶜ` 上连续以保证 `jac_lim`）。

2. **上次相切平台反例与三线共点已被新条件严格封死**\
   [SardSurface.lean](../Lean/BKP/SardSurface.lean) `PairAt`（97 行）要求局部同胚 `e` 在开集上等于 $(f_{e(0)}, f_{e(1)})$ 且局部逆 `e.symm` 在像点 $C^\infty$。由链式法则，$\mathrm df_{e(0)}(x)$ 与 $\mathrm df_{e(1)}(x)$ 在交点处必线性无关，并在缩小邻域后直接成为局部光滑笛卡尔坐标，彻底排除了一切相切及平台退化；`SardSurface.triple` 与 `InPosition.triple` 排除了三互异标号同步命中阈值。

---

## 二、分区树中五类几何退化的逐项核查

原稿 §3.3 在补齐 `InPosition` 与 $w|_{Y\setminus F}$ 连续性后**未发现原稿层面的数学反例**；以下检验各退化情形在正负内缩下的稳定性（[RegularBall.lean](../Lean/BKP/RegularBall.lean) 与 [SmoothCoarea.lean](../Lean/BKP/SmoothCoarea.lean) 已借 `Coarea.area_measure` 接通 `μHE[2] = areaMeasure M`；`slices_of_smooth` 保留的沿圈可微 `hd`、`LocallyFlat`、`LevelCurves` 属逻辑独立的待证桥梁）：

1. **历史标签重复约束（含 `local_of_smooth` 中未受 `Labels` 约束的任意 `a : ℕ → Fin m → Fin m`）**\
   展开 `Tree.region g perm R t a j i δ`（$d := j+1$，$u_h := t\,\mathrm{radius}\ R\ h$）：
   - **同层无重复**：固定 $h \le j$，胜者约束为 $u_h - g_{a_h(i)} > d\delta$，败者约束对 `perm k < perm (a_h i)` 取 $g_k - u_h > d\delta$。因 `perm` 单射，$k \neq a_h(i)$，故每个约束对应唯一的二元组 $(\text{标号}, \text{尺度}) \in \mathrm{Fin}\ m \times \{0,\dots,j\}$，不存在字面重复不等式。
   - **跨层同标号重复不受 `e : Fin 2 ↪ Fin m` 遗漏影响**：若同一标号 $k$ 在不同层 $h_1 < h_2$ 重复出现，虽不在 `InPosition.pair`（要求二互异标号）范围内，但当 $m > 0$ 时，由 `local_of_smooth` 的 `ha` 取 $x = p_i$ 得 $0 \le |f_i(p_i)| < \mathrm{radius}\ R\ N / 100$，自动迫使 $R > 0$。结合 $t \in [1,2]$，有 $u_{h_1} - u_{h_2} \ge u_{h_2} \ge R_N > 0$。即便 $k$ 在 $h_1, h_2$ 一胜一败导致两阈值相向移动（$u_{h_1} - d\delta$ 与 $u_{h_2} + d\delta$），只要 $|\delta| < \frac{R_N}{4(j+1)}$，两阈值仍相隔 $> R_N/2$，其水平集在 $M$ 上**恒不相交**（若 $h_1$ 败而 $h_2$ 胜，则 $|\delta| < \frac{R_N}{4(j+1)}$ 时 `region` 恒为空集）。同理，若有三条移动水平集共点且其中两条同标号，则在该邻域内根本不可能相交；若三标号互异，则由 `InPosition.triple` 及紧性排除。

2. **靠近临界点、极点与非连通/空水平在正负内缩（$\delta \in (-\delta_0, \delta_0)$）下的行为**\
   - **临界值与极点隔离**：紧曲面上 $\mathrm{Crit}(f_i)$ 与有限集 $F$ 均紧。`InPosition.single` 保证 $t R_h - c s_i \notin f_i(\mathrm{Crit}(f_i) \cup F)$（$\mathbb R$ 中紧集），故存在正距离 $\eta_1 > 0$，使 $|\delta| < \frac{\eta_1}{2(j+1)}$ 时正负扫描带 $\{|g_i - t R_h| \le (j+1)|\delta|\}$ 完全脱离临界点（不会在 $\delta < 0$ 或 $\delta > 0$ 从局部极值点爆出新连通圆或发生鞍点分岔）与极点 $F$（在此紧带内连续权 $w$ 有正下界与有限上界）。\
   - **`PairAt` 的开性与空区域双侧稳定性**：对 $C^\infty$ 映射 $F=(f_{e(0)}, f_{e(1)})$，由 `SardSurface.patch_regular` 知 `PairAt F x` 等价于局部图下 $\det D F(x) \neq 0$，故坏集 $B_e := \{x : \neg\mathrm{PairAt}\ F\ x\}$ 为紧集。`InPosition.pair` 使二元阈值落在 $F(B_e)^c$（开集）中，从而对充分小的双侧扰动 $\pm(j+1)\delta$ 保持全部交点满足 `PairAt`（进而由 `finite_pair` 知交点有限）。特别地，若某历史使 $U(0) = \mathrm{region}\dots 0 = \emptyset$，则双侧邻域 $|\delta| < \delta_0$ 内**必有 $U(\delta) = \emptyset$**：若不然，存在 $\delta_n \to 0$ 及 $x_n \in U(\delta_n)$，紧性给出聚点 $x_*$ 满足全体约束 $\phi_r(x_*) \ge 0$；按在 $x_*$ 处取零的约束个数讨论（$0$ 个即 $x_* \in U(0)$；$1$ 个由 $\mathrm d\phi_r(x_*) \neq 0$ 在邻域内取正；$2$ 个必异标号，由 `PairAt` 局部映满 $\mathbb R^2$ 原点邻域从而命中第一象限 $\{u>0,v>0\}$；$\ge 3$ 个已排除），均推出 $U(0) \neq \emptyset$，矛盾。这消除了 `MovingArcs.formula` 采用双侧 `𝓝 0` 时在 $\delta < 0$ 突生新区域的隐患。

---

## 三、不用整体流构造 `MovingArcs` 全部字段的最简严格路线

将固定节点的有限约束无重复地记为 $\Phi = \{\phi_1, \dots, \phi_M\}$（每个 $\phi_r$ 为 $u_h - g_{a_h(i)}$ 或 $g_k - u_h$），令 $a(\delta) := (j+1)\delta$，则 $U(\delta) = \bigcap_{r=1}^M \{\phi_r > a(\delta)\}$。无需构造梯度流 $\Psi_a$，亦无需一维紧流形圆分类，直接复用 [CoareaSmooth.lean](../Lean/BKP/CoareaSmooth.lean) 已有的 `regular_patch` 与 `Coordinates.arc` 即可闭合：

1. **边界分解（双侧 $|a| < a_0$）**\
   由第二节紧性选取 $a_0 \in (0, R_N/4)$，使 $|a| < a_0$ 时单约束正则且避 $F$、异标号双约束交集满足 `PairAt`（同标号空交）、无三交。令 $A_r(a) := \{\phi_r = a\} \cap E_r(a)$，其中 $E_r(a) := \bigcap_{q \neq r} \{\phi_q > a\}$。若 $x \in A_r(a)$，因 $\mathrm d\phi_r(x) \neq 0$ 且其余 $\phi_q > a$ 在邻域保持，$x \in \mathrm{frontier}(U(\delta))$；反之，$x \in \mathrm{frontier}(U(\delta)) = \overline{U(\delta)} \setminus U(\delta)$ 满足 $\forall q, \phi_q(x) \ge a$ 且至少一式取等，至多两式同时取等，双等式点落在有限横截交集 $K(a) = \bigcup_{r < q}(\{\phi_r = a\} \cap \{\phi_q = a\})$ 中。因 `ν = (μH[1]).withDensity (ENNReal.ofReal ∘ w)` 满足单点测度为零（`[NullSingletonClass ν]`），$\nu(K(a)) = 0$，又 $A_1(a),\dots,A_M(a)$ 两两不交，得
   $$\nu\big(\mathrm{frontier}(U(\delta))\big) = \sum_{r=1}^M \nu\big(A_r(a(\delta))\big). \tag{1}$$

2. **矩形子浸没图上的支撑问题与局部单位分解**\
   对每个 $r$，紧集 $C_r := \{\phi_r = 0\}$（允许非连通或空）上处处有 $\mathrm d\phi_r \neq 0$ 且 $C_r \cap F = \emptyset$。对光滑函数 $\phi_r$ 直接调用 `CoareaSmooth.regular_patch`，并用线性微分同胚把图域裁成有限个开矩形：
   $$\psi_{r,\alpha} : (-\eta_r, \eta_r) \times I_{r,\alpha} \xrightarrow{\;\sim\;} U_{r,\alpha} \subset M \setminus \big(\mathrm{Crit}(\phi_r) \cup F\big), \qquad I_{r,\alpha} = (c_{r,\alpha}, d_{r,\alpha})\text{ 有界},\quad \phi_r(\psi_{r,\alpha}(a,z)) = a,$$
   使紧缩开集仍覆盖 $C_r$（$1 \le \alpha \le L_r$；若 $C_r = \emptyset$ 取 $L_r = 0$）。\
   - **为何不能用 Borel 消重 `disjointed`**：若令 $S_\alpha = U_{r,\alpha} \setminus \bigcup_{\beta < \alpha} U_{r,\beta}$，前图边界 $\partial U_{r,\beta}$ 在 $(a,z)$ 坐标中随 $a$ 倾斜移动且不受 `InPosition` 横截保护，会导致水平截口零集不可数或逐点极限失效。\
   - **矩形图上的双支撑条件**：在开覆盖 $\{U_{r,\alpha}\}_\alpha \cup \{M \setminus C_r\}$ 上取连续单位分解，保留前 $L_r$ 项 $\chi_{r,\alpha} : M \to [0,1]$，满足：\
     (i) **矩形内紧支撑** $\mathrm{supp}(\chi_{r,\alpha}) \subset U_{r,\alpha}$：因紧集 $\psi_{r,\alpha}^{-1}(\mathrm{supp}\,\chi_{r,\alpha}) \subset (-\eta_r,\eta_r) \times I_{r,\alpha}$，存在 $\bar a_r \in (0,\eta_r)$ 与闭子区间 $J_{r,\alpha} \subset I_{r,\alpha}$，使 $|a| \le \bar a_r$ 时切片 $z \mapsto \chi_{r,\alpha}(\psi_{r,\alpha}(a,z))$ 恒支撑在 $J_{r,\alpha}$ 内——**既消除了水平弧随 $a$ 变动从横轴端点 $\{c_{r,\alpha}, d_{r,\alpha}\}$ 滑入滑出的边界泄漏，又使连续函数 $w(\psi_{r,\alpha})\sqrt{G^{(r,\alpha)}_{zz}}$ 在紧集 $[-\bar a_r, \bar a_r] \times J_{r,\alpha}$ 上取得有限上界 $K_{r,\alpha} < \infty$**；\
     (ii) **管状全覆盖**：存在开集 $W_r \supset C_r$ 使 $\sum_{\alpha=1}^{L_r} \chi_{r,\alpha}|_{W_r} \equiv 1$。因紧集 $M \setminus W_r$ 上 $|\phi_r|$ 有正下界 $\eta'_r > 0$，当 $|a| < \min(\bar a_r, \eta'_r)$ 时**整条**（含所有非连通分支的）水平集 $\{\phi_r = a\} \subset W_r$。

3. **由局部子浸没分割统一处理的 `MovingArcs` 全部字段与关键等式**\
   将全体矩形指标 $(r,\alpha)$ 排成有限序列，取斜率为 $1$ 的平移 $\tau_{r,\alpha} : \widetilde I_{r,\alpha} \xrightarrow{\sim} I_{r,\alpha}$，使有界开区间族 $\{\widetilde I_{r,\alpha}\}$ 在 $\mathbb R$ 上两两不交。取 $\bar\delta > 0$ 使 $(j+1)\bar\delta < \min(a_0, \min_r \min(\bar a_r, \eta'_r))$，令 `n := M`，以下字段**全部在同一组矩形图分割上统一定义**：
   - `jac δ s`：当 $|\delta| \le \bar\delta$ 且 $s \in \widetilde I_{r,\alpha}$（记 $z = \tau_{r,\alpha}(s)$）时，
     $$\mathrm{jac}(\delta, s) := \chi_{r,\alpha}\big(\psi_{r,\alpha}(a(\delta), z)\big)\, w\big(\psi_{r,\alpha}(a(\delta), z)\big)\sqrt{G^{(r,\alpha)}_{zz}(a(\delta), z)}, \tag{2}$$
     其余 $(s,\delta)$ 处取 $0$。
   - `majorant s`：$\sum_{r,\alpha} K_{r,\alpha}\,\mathbf{1}_{\widetilde I_{r,\alpha}}(s)$（有界开区间指示函数的有限和直接给出 `int_majorant` 与 $|\delta| < \bar\delta$ 时的 `jac_bound`）。
   - `test q δ s`（$q \in \mathrm{Fin}\ M$）：当 $|\delta| \le \bar\delta$、$s \in \widetilde I_{r,\alpha}$ 且 **$q \neq r$** 时取 $\phi_q(\psi_{r,\alpha}(a(\delta), z)) - a(\delta)$；在 **$q = r$（当前激活约束自身）或 $s \notin \bigsqcup_{r,\alpha} \widetilde I_{r,\alpha}$ 或 $|\delta| > \bar\delta$ 时统一置为常值 `1`**。
   - `jac_meas`、`test_meas`、`jac_lim`、`test_lim`：对 $|\delta| < \bar\delta$，在每个开区间 $\widetilde I_{r,\alpha}$ 上为连续函数、补集上为常值，故 Borel 可测，且由 $\chi_{r,\alpha}, w|_{F^c}, \sqrt{G_{zz}}, \phi_q, \psi_{r,\alpha}$ 的连续性对**每个** $s \in \mathbb R$ 逐点收敛到 $\delta = 0$。
   - `crossings`：对固定 $q$，$\{s : \mathrm{test}(q, 0, s) = 0\} = \bigsqcup_{r \neq q, \alpha} \tau_{r,\alpha}^{-1}\{z \in I_{r,\alpha} : \phi_q(\psi_{r,\alpha}(0,z)) = 0\}$。因 $\psi_{r,\alpha}(0,\cdot)$ 单射映入 $\{\phi_r = 0\}$，每片零集单射嵌入有限集 $\{\phi_r = 0\} \cap \{\phi_q = 0\}$，故为有限集（从而 `.Countable`）。
   - `formula`（双侧 $|\delta| < \bar\delta$，属 `𝓝 0`）：对每个 $(r,\alpha)$，直接应用 `Coordinates.arc`（该定理对**任意固定实数 $a$** 给出 $(\mu_H^1)|_{U_{r,\alpha} \cap \{\phi_r = a\}} = \mathrm{map}(\psi_{r,\alpha}(a,\cdot))(\mathrm{volume} \cdot \sqrt{G_{zz}(a,\cdot)})$），结合式 (1) 与 $\{\phi_r = a\} \subset W_r$ 上的 $\sum_\alpha \chi_{r,\alpha} = 1$：
     $$\begin{aligned}
     P(\delta) &= \sum_{r=1}^M \nu.\mathrm{real}\big(A_r(a(\delta))\big)
     = \sum_{r=1}^M \sum_{\alpha=1}^{L_r} \int_{U_{r,\alpha} \cap \{\phi_r = a(\delta)\}} \chi_{r,\alpha}(x)\, w(x)\, \mathbf{1}_{E_r(a(\delta))}(x)\,\mathrm d\mu_H^1(x) \\
     &= \sum_{r=1}^M \sum_{\alpha=1}^{L_r} \int_{I_{r,\alpha}} \chi_{r,\alpha}\big(\psi_{r,\alpha}(a(\delta),z)\big)\, w\big(\psi_{r,\alpha}(a(\delta),z)\big)\sqrt{G^{(r,\alpha)}_{zz}(a(\delta),z)}\,\mathbf{1}_{\{\forall q \neq r,\; \phi_q(\psi_{r,\alpha}(a(\delta),z)) > a(\delta)\}}\,\mathrm dz \\
     &= \int_{\mathbb R} \mathbf{1}_{\{\forall q,\; 0 < \mathrm{test}(q, \delta, s)\}}(s)\,\mathrm{jac}(\delta, s)\,\mathrm ds. \tag{3}
     \end{aligned}$$
