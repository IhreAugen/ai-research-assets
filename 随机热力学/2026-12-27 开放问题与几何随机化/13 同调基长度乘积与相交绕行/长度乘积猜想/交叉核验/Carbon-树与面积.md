# 树构造、共面积与局部坐标特例的反例审查

本报告仅依据 [bkp-expanded.tex](../bkp-expanded.tex) 及 [Lean/BKP](../Lean/BKP/) 内的 [Tree.lean](../Lean/BKP/Tree.lean)、[Coarea.lean](../Lean/BKP/Coarea.lean)、[CoareaUses.lean](../Lean/BKP/CoareaUses.lean)、[CoareaBall.lean](../Lean/BKP/CoareaBall.lean)、[CoareaCoordinates.lean](../Lean/BKP/CoareaCoordinates.lean)、[Thick.lean](../Lean/BKP/Thick.lean)、[Charts.lean](../Lean/BKP/Charts.lean) 撰写，重点检验引理 4、5、8 的几何假设、反例边界与模块接口。

---

## 一、具体反例与隐含不变量

1. **`CriticalValues.pair` 仅要求交集可数，不足以支撑 `MovingArcs.formula`（相切平台反例）**\
   - **定位**：[Tree.lean](../Lean/BKP/Tree.lean) `CriticalValues`（2033 行）、`MovingArcs.formula`（1731 行），[CoareaUses.lean](../Lean/BKP/CoareaUses.lean) `LocalApproximation`（48 行），对照原稿 §3.3 `Lemma 4`（"What is fixed before choosing the order" 与式 `(eq:limitbd)`）。\
   - **反例**：`CriticalValues.pair` 仅约束不同标签水平集交集 `.Countable`，未要求梯度线性无关。在平坦局部坐标中取 $\phi_1(u,v)=v$ 与 $\phi_2(u,v)=\frac{7}{5}v - g(u)$，其中光滑函数 $g\ge 0$ 满足 $g(u)=0 \Leftrightarrow u=0$、$|g'|\le 1/4$（故 $|\nabla\phi_1|=1$，$|\nabla\phi_2|<1.43\le 3/2$），且在一列 $a_n\downarrow 0$ 处有正长平台 $g|_{I_n}\equiv \frac{2}{5}a_n$。在 $\delta=0$ 处 $\{\phi_1=0\}\cap\{\phi_2=0\}=\{(0,0)\}$ 为单点（满足 `pair` 与 `MovingArcs.crossings`）；但在任意小 $\delta_n = a_n/(j+1)>0$ 处，$\{\phi_1=a_n\}$ 与 $\{\phi_2=a_n\}$ 在正长线段 $S_n = I_n\times\{a_n\}$ 上完全重合，上方 $v>a_n$ 即为开区域 $V(\delta_n)$，故 $S_n \subset \operatorname{frontier}(V(\delta_n))$ 贡献正周长 $|I_n|$。然而在 $S_n$ 上两条曲线的其余测试值 `test k δ_n s = φ_k - a_n` 均为 `0`，严格指示集 `{s | ∀ k, 0 < test k δ_n s}` 将整段 $S_n$ 漏计，导致 `MovingArcs.formula` 在任意接近 $0$ 的正数处失效。\
   - **极点奇权推论**：原稿 §5.1 在帽极点 $p\in F$ 处取奇权 $w=(\sin\theta)^{-1}\sim r_0/\operatorname{dist}(p,\cdot)$。若某条光滑正则水平圆 $C=\{f_i=y\}$ 穿过极点 $p\neq p_i$，沿弧长有 $w(C(s))\sim r_0/|s|$，从而 $\nu(C)=\int_C w\,\mathrm d\mathcal H^1 = \top$。因此实例化 `LocalApproximation` 时，**必须**超越 `CriticalValues` 字面字段，在 `critical.N 1` 中并入有限奇点像集 $f_i(F)$（否则违反 `CriticalValues.length` 与 `MovingArcs.int_majorant`），在 `critical.N 2` 中放入 $(f_i,f_k)$ 的完整二维 Sard 临界值集以保证真横截，并在 `critical.N 3` 中放入三标签映射的像集以排除三线共点。因 `LocalApproximation` 将 `critical` 与 `arcMotion` 捆绑在同一存在量词内，这在光滑曲面上可一致实现，但属于未写进 `CriticalValues` 字段的强隐含不变量。

2. **新特例 `Charts.short_basis_of_charts` 非空真、无错译，但对“同调厚而几何薄”曲面失效**\
   - **定位**：[Charts.lean](../Lean/BKP/Charts.lean) `ControlledChart`（22 行）、`ControlledChart.area`（105 行）、`short_basis_of_charts`（147 行），对照原稿 `Lemma 8–9` 与 `Theorem 1`。\
   - **非空真与换算核验**：在归一化曲面 $Y$（面积为 $b$）上，平坦方环面 $\mathbb R^2/(\sqrt 2\mathbb Z)^2$（$b=2,\operatorname{inj}=1/\sqrt 2>1/2$）、圆度量 $\mathbb{RP}^2$（$b=1,\operatorname{inj}=\frac{1}{2}\sqrt{\pi/2}\approx 0.627>1/2$，$B(x,1/8)$ 上法坐标伸缩 $\approx 1.017 < 21/20$），以及注入半径 $>1/2$ 的常曲率 $-\kappa^2$ 双曲闭曲面（Gauss–Bonnet 给 $\kappa=\sqrt{2\pi(g-1)/g}<\sqrt{2\pi}$，半径 $1/8$ 球上 $\sinh(\kappa/8)/(\kappa/8)\approx 1.016 < 21/20$，涵盖 Katz–Sabourau 大收缩极值族）均逐点满足 `ControlledChart`，绝非空真。`ControlledChart.area` 借 `Fin 2 → ℝ`（$L^\infty$ 度量下 `μH[2] = volume`）中边长 $1/6$ 方块嵌入 $L^2$ 半径 $5/42$ 圆盘（$(21/20)\cdot(5/42)=1/8$），推出 `(areaMeasure X).real (ball x (1/8)) ≥ (π/4)/36/(21/20)² = 25π/3969 > 1/53`，常数 $53+1=54$ 完全严密且绕开了共面积公式。\
   - **几何反例（覆盖面窄于原稿厚核）**：取面积为 $b$ 且 $\operatorname{sys}_2(Y)\ge 1$ 的闭曲面，在其上捏出一条周长 $\varepsilon \ll 1$ 的**零同调分离测地细颈**（如连接小面积球泡）。此时 `UnitSystole Y` 与原稿 `Lemma 8–9` 照常成立；但细颈上任一点的 `ball x (1/2)` 环绕整条细颈而含不可嵌入平面的环带（或曲率无界），无法拥有映入 $\mathbb R^2$ 凸开集且在 $1/8$ 尺度上 $21/20$-双 Lipschitz 的 `ControlledChart`。

---

## 二、假设偏强或构造时需额外覆及的条件

1. **`MovingArcs.formula` 使用双侧邻域 `𝓝 (0 : ℝ)` 而非右邻域 `𝓝[>] 0`**（[Tree.lean](../Lean/BKP/Tree.lean) 1731 行对照原稿 §3.3）\
   原稿与 `choose_margin` 只用内缩 $\delta > 0$（及 $\delta = 0$），其余字段 `jac_meas`、`jac_bound`、`jac_lim` 也均用 `𝓝[>] 0`，唯独 `formula` 要求双侧邻域 `𝓝 0`（含向外扩张 $\delta < 0$）。在无边紧曲面上，只要 `N 3` 排除了三线共点，法向流管状邻域确实覆盖 $(-\varepsilon,\varepsilon)$；但若未排除两两横截的三线共点（如 $\phi_1=v-u,\phi_2=v+u,\phi_3=-v$），$\delta \ge 0$ 时区域恒空而 $\delta < 0$ 时生成正周长三角形，增加了实例化负担。

2. **`tree_from_surface_data` 与 `tree_from_local` 对任意 `R > 0, J : ℕ` 全称量化**（[Tree.lean](../Lean/BKP/Tree.lean) 2187 行、[CoareaUses.lean](../Lean/BKP/CoareaUses.lean) 85 行）\
   调用者须对未满足终端分离尺度的任意 `R > 0, J` 提供 `LocalApproximation`。因原稿 `Lemma 5`（`lem:approx`）对任意正精度 $R_J/100 > 0$ 均可光滑逼近 $1$-Lipschitz 距离函数，该全称量词在光滑曲面上仍可满足。

---

## 三、接口未衔接（模块间测度与拓扑断层）

1. **`μHE[2]` 与 `areaMeasure` / `surfaceArea` 尚未接通**\
   [CoareaCoordinates.lean](../Lean/BKP/CoareaCoordinates.lean) `Atlas.of_coordinates`（156 行）输出的面积测度是来自外部 `BKP.CoareaFrame` 的 `μHE[2]`；而 [Thick.lean](../Lean/BKP/Thick.lean) 独立定义 `areaMeasure X := ENNReal.ofReal (Real.pi / 4) • μH[2]`，其 `thick_from_slices`（85 行）要求 `Ball.Sliceable (areaMeasure X) γ c`。两文件互不导入，本批文件中既无 `μHE[2] = areaMeasure X` 的桥接定理，也未将 [CoareaBall.lean](../Lean/BKP/CoareaBall.lean) `toSlices` 接入 `thick_from_slices`。

2. **`Tree.Construction` 仅输出开集与拓扑 `frontier` 测度，缺原稿 `Lemma 4` 的带角点子曲面与简单闭路分解**\
   [Tree.lean](../Lean/BKP/Tree.lean) 用终端簇 `cluster a j i` 标记节点，将同历史的所有点保留为单一开集 `Z.domain j C`（不拆连通分支），严密处理了**非连通区域**与全空间情形下的叶间距离界（`label_diameter`、`Construction.distance`）、双侧界面重数 $\le 2$（`frontier_card_le_two`、`levelPerim_le`）、父子闭包嵌套（`nested`）、全树边界两两互斥（`frontiers_disjoint`），并借严格内缩 `closure (region ... δ) ⊆ region ... 0` 在 `avoids_forbidden` 中自动推开一切禁点 $x\in F$。但源码注释（40、2181 行）亦明言：未证 $K_e = \overline{U_e}$ 为紧嵌入子曲面、$U_e = \operatorname{Int} K_e$，亦未将 `frontier (Z.domain j C)` 参数化为有限条互不相交的分段光滑简单闭路 `Path`。而原稿 §5.2 `Lemma 17`（`lem:dual`，在挖去极点小圆盘的 $K'_e$ 上取模二基本链边缘 $[D_e]$）、§5.1 测度投影转曲线长度及 §6.2 `Lemma 21`（`lem:separate`）均直接依赖这一微分拓扑结构。

3. **光滑黎曼曲面上的局部分析输入尚未闭合**：原稿 `Lemma 5`（`lem:approx` 光滑距离逼近）、子浸没图上的度量冻结条件 `Coarea.Freezing`（[CoareaCoordinates.lean](../Lean/BKP/CoareaCoordinates.lean) 24 行）及正则水平圈的横截奇偶性 `Ball.SectionData`（[CoareaBall.lean](../Lean/BKP/CoareaBall.lean) 107 行）在本批文件中仍作为待实例化的接口假设。

---

## 四、已核实的严密机制与审阅范围不足

1. **已排除漏洞的关键形式化机制**：\
   - **跨尺度共同随机参数**：`Tree.choose_common_offsets`（1983 行）利用正测等位集至多可数（`shifts_remove_ties`，仅需 `[SFinite μ]`）与可数交 `ae_all_iff`（一次覆盖全体 `j : Fin n → ℕ`）先固定平移 $s$；随后对所有层共用的 $(\sigma,t)$ 求积分，并由 `select_regular`（450 行）直接取到正则且总费用 $\le 24 H_m W$ 的样本（省去原稿 $24\to 25$ 的 Markov 损失，直接留出 $+2 H_m W$ 给 `choose_margin` 内缩至 $26 H_m W$）。\
   - **`μH[1]` 非 $\sigma$-有限陷阱、一维系数与几乎处处可积**：二维曲面上 `μH[1]` 非 $\sigma$-有限；[Coarea.lean](../Lean/BKP/Coarea.lean) `Chart.on_piece` 与 `regular_lintegral` 改在局部坐标平面 $\mathbb R^2$ 上应用 Tonelli 定理并用 `disjointed` 拼接，完全不要求 `SigmaFinite σ`。`Atlas.weighted`（349 行）先由面积积分有限推出 `∀ᵐ a, ν {f = a ∧ E} < ⊤`，再取 `ν.real`，封死了 `⊤.toReal = 0` 漏计无穷弧长的风险。[CoareaBall.lean](../Lean/BKP/CoareaBall.lean) `simple_length`（70 行）严格证明了 `[0,1)` 单射闭路的未归一化 `μH[1]` 恰等于曲线长度 `p.length`（一维无需额外常数）；单点直径为零亦使 `μH[1]` 及其加权测度 `ν = (μH[1]).withDensity w`（即使 $w$ 在极点无界，因单点测度为零积分仍为零）自动满足 `[NullSingletonClass ν]`。

2. **审阅范围不足（外部未读依赖，不视为错误）**：\
   `BKP.CoareaFrame`（`μHE[2]`、`planeScale`、`calibrated_area`、`coordinate_density` 的具体定义）、`BKP.TreeProjection`（`CoareaBall.length_le_image` 调用的 `ControlAt` 与 `projected_length`），以及 `Thick.lean`、`Charts.lean` 导入的 `BKP.Local`（`vanish_in_chart`、`riemannian_intrinsic`）、`BKP.Area`（`finite_area`）、`BKP.Represent`、`BKP.Skeleton`（`LoopBasisWithin`、`core_from_balls`）与 `BKP.Assembly`（`L_pos`）。
