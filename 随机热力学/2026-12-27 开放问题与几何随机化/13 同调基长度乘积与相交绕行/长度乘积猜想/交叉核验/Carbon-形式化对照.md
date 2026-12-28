# 原命题与 Lean 4 形式化敌意对照审查

本报告严格限于 [bkp-expanded.tex](../bkp-expanded.tex)、[Lean/README.md](../Lean/README.md) 及七个限定源码文件（[Target.lean](../Lean/BKP/Target.lean)、[Singular.lean](../Lean/BKP/Singular.lean)、[AreaPositive.lean](../Lean/BKP/AreaPositive.lean)、[Surface.lean](../Lean/BKP/Surface.lean)、[Geodesic.lean](../Lean/BKP/Geodesic.lean)、[Pair.lean](../Lean/BKP/Pair.lean)、[Ball.lean](../Lean/BKP/Ball.lean)），在不要求全猜想已证完的前提下，排查**即便 Lean 零 `sorry` 编译通过仍会偏离、悬空或改变原结论**的量词、类型、参数与几何假设。

---

## 一、真正错译（独立谓词在边界或一般类型下失真）

1. **`BKP.HasShortBasis` 在 `b = 0` 处因除零全函数化退化为假**（[Target.lean](../Lean/BKP/Target.lean) `HasShortBasis`；波及 [Surface.lean](../Lean/BKP/Surface.lean) `short_basis_iff_loops`）\
   `HasShortBasis R X b C` 未内嵌 `0 < b`。当 `b = 0`（如 $M = S^2$，$H_1(S^2; R) = 0$，空族本应构成平凡基）时，Lean 约定 `(0 : ℝ)⁻¹ = 0`、`(∏ i : Fin 0, _) ^ 0 = 1`，而右端 `surfaceArea X / (0 : ℝ) = 0` 使 `C * Real.sqrt 0 = 0`，不等式化为恒假的 `1 ≤ 0`。虽然 `SurfaceClaim` 与 `BKPClaim` 分别以 `0 < modTwoRank M`、`2 ≤ modTwoRank M` 挡住该点（与原稿 `Theorem 1` 的 $b \ge 1$ 一致），但 `HasShortBasis` 作为独立谓词在 `b = 0` 处失真；`Surface.short_basis_iff_loops` 对任意 `{b : ℕ}` 成立，仅因 `b = 0` 时两侧同为 `False`。

2. **`BKP.Pair.Transverse` 作为一般点集谓词并非几何横截**（[Pair.lean](../Lean/BKP/Pair.lean) `Transverse`、`HasPair`）\
   `Transverse T U y` 对任意子集 `T U : Set X` 仅要求存在 $\kappa < 2, \varepsilon > 0$，使 $0 < t < \varepsilon$ 时满足 `dist z y = t`、`dist w y = t` 的点恒有 `dist z w ≤ κ * t`。\
   **反例**：在 $\mathbb R^2$ 取两条**完全重合的半射线**（或同向尖点曲线）$T = U = [0,1) \times \{0\}$，$y = (0,0)$。对 $t \in (0,1)$，距 $y$ 为 $t$ 的点仅有 $z = w = (t,0)$，故 `dist z w = 0 ≤ 0 * t`，`Transverse T T y` 以 $\kappa = 0$ 成立，但两集完全重合。\
   **为何在 `HasPair` 中未致主结论失真**：`HasPair` 作用于 `ClosedGeodesic` 的像集 `Trace c`、`Trace d`。因 `ClosedGeodesic.localMin` 用 `circleGap` 约束了跨过接缝 $0 \equiv 1$ 的局部极小性，光滑曲面上闭测地线在每点（含基点）必同时伸出 $\pm v$ 两侧分支；若两测地线在 $y$ 相切（$v = \pm w$），取反向分支即得 $\operatorname{dist}(z_+, w_-) = 2t - o(t)$，排除了单侧分支反例。但 `Transverse` 若复用于带端点弧段或折线即刻失效。

---

## 二、加强或削弱（相对原稿命题的条件与结论偏移）

1. **主目标遗漏定理 1 的可定向整系数部分**（[Target.lean](../Lean/BKP/Target.lean) `SurfaceClaim`、`BKPClaim` 对照原稿 `Theorem 1`）\
   原稿 `Theorem 1` 除模二界外，还断言：**若 $S$ 可定向，同一界对 $H_1(S;\mathbb Z)$ 的整基成立，且其模二约化亦为模二基**。`Target.lean` 虽将 `HasShortBasis R` 写成对 `CommRing R` 多态，却未定义可定向性，也未声明任何 `R = ℤ` 的目标命题，实质削弱了 `Theorem 1` 的目标范围。同理，[Pair.lean](../Lean/BKP/Pair.lean) `HasPair` 只给出模二配对 `J.form (Cls c) (Cls d) = 1`，省略了原稿 `Corollary 2` 证明末尾“可赋定向使整相交数为 $+1$”的结论。

2. **引理 6（`lem:min`）在 `Geodesic.lean` 中拆出代表存在性并放宽系数环**（[Geodesic.lean](../Lean/BKP/Geodesic.lean) `geodesic_minimizer`、`shorten_loop`、`shorten_basis`）\
   原稿 `Lemma 6` 对 $R \in \{\mathbb F_2, \mathbb Z\}$ 无条件断言**每个**非零类 $a \in H_1(X;R)$ 均由常速闭测地线达到正下确界 $m_R(a)$（第一步须证每类有**单条**可求长闭路代表）。`Geodesic.geodesic_minimizer` 则将一条已知有限长闭路 `(p : Path x x)` 作为**输入前提**（单文件内削弱了无条件存在性），换取对任意 `[CommRing R]` 与紧内蕴空间成立的加强。此拆分在代数上必不可少：**反例**：取环面 $\mathbb T^2$ 与四元域 $R = \mathbb F_4 = \mathbb F_2[\alpha]/(\alpha^2+\alpha+1)$，任意单闭路的同调类均落在 $H_1(\mathbb T^2;\mathbb Z)\otimes 1$ 内，非零类 $\alpha e_1 \in H_1(\mathbb T^2;\mathbb F_4)$ 无任何单闭路代表；故无条件单闭路代表性对一般交换环不成立。

3. **引理 8、9（`lem:ball`、`lem:net`）在 `Ball.lean` 中被条件化并与 `surfaceArea` 解耦**（[Ball.lean](../Lean/BKP/Ball.lean) `area_lower`、`core_from_slices`）\
   原稿 `Lemma 8`（$\operatorname{area} B_Y(x,R) \ge 2R^2$）与 `Lemma 9`（$\sum_{j=1}^q \ell(\xi_j) \le (32B+q)L_q$）是 $\operatorname{sys}_2(Y)\ge 1$ 光滑闭曲面上的无条件结论。`Ball.area_lower` 与 `Ball.core_from_slices` 则将光滑逼近、Sard 定理、共面积不等式及交点奇偶性全部打包为假设 `(ha : Sliceable μ γ c)`，并对**任意有限 Borel 测度** `(μ : Measure X) [IsFiniteMeasure μ]` 参数化。\
   **反例（常数膨胀）**：在面积为 $B$ 的曲面上取 $\mu = 2\,\mathrm{area}_g$，因 `Slices.coarea` 仅要求单向上界 `(∫ t in a..b, perimeter t) ≤ (1+ε) * μ.real (f ⁻¹' Ioo a b)`，放大 $\mu$ 反而更易满足 `Sliceable μ`，`core_from_slices` 照常通过，但上界膨胀为 `(64 * B + q) * L q`。

4. **局部定理的条件弱化（结论更强）**\
   [Surface.lean](../Lean/BKP/Surface.lean) 证明 `short_basis_iff_loops`、`surface_H1_finite`、`surface_shortest_sum`、`surface_shortest_product` 时省去了 `[ConnectedSpace M]`、`[IsManifold 𝓘(ℝ, Plane) ∞ M]` 与光滑黎曼丛假设；[Pair.lean](../Lean/BKP/Pair.lean) 中引理 7 对应物 `product_basis_halves`、`sum_basis_halves` 推广至一般内蕴度量空间，并将简单性拆为 `Protected.simple`（`Set.InjOn u.p (Set.Ico 0 1)`）。

---

## 三、尚缺桥梁（接口间尚未闭合的几何与拓扑环节）

1. **共面积测度 `μ` 到 `surfaceArea` 的等同及 `Sliceable` 构造**\
   `Target.surfaceArea` 采用 `(Real.pi / 4) * (μH[2] univ).toReal`，原稿 §2.2 共面积公式针对坐标面积元 $\sqrt{\det g}\,\mathrm dx$，而 `Ball.lean` 使用抽象测度 `μ` 并把半圈奇穿越 `odd`、零类偶相交 `even` 放入 `SectionData` 字段。已读文件尚未构造黎曼曲面上的 `Sliceable`，亦未桥接 $\sqrt{\det g}\,\mathrm dx$ 与 `(π/4) • μH[2]`。

2. **相交对推论中的正交法坐标初值接口与模二 Poincaré 对偶**（[Pair.lean](../Lean/BKP/Pair.lean) `pair_of_short_basis`、`GermLaw`、`InitialData`、`LocalUpper`、`Intersection`）\
   `pair_of_short_basis` 依赖未证假设 `(geo : GermLaw X)` 与 `(J : Intersection X)`：
   - `InitialData.germ` 虽将 `GermLaw` 归结为 `InitialData D y` 与 `LocalUpper D y`，但 `Direction` 要求 `‖v‖ = 1` 且导数为 `c.len • v`，`LocalUpper` 要求任意 $K > 1$ 的局部距离上界——**直接取一般图册 `chartAt Plane y`（$g_{ij}(y) \ne \delta_{ij}$）时两者均不成立**，必须在每点 $y$ 构造使 $\mathrm d D_y$ 为线性等距的正交法坐标 $D_y$，并由 `ClosedGeodesic.localMin` 补齐测地线光滑性与初值唯一性。
   - `Intersection X` 要求 `H1 F₂ X` 上非退化、交替（`form x x = 0`）且不相交简单闭测地线配对为零。在不可定向平坦 Klein 瓶（$b=2$）上，$y=0$ 与 $y=1/2$ 两条平行不相交简单闭测地线分属不同类 $e_1 \ne e_1+e_2$，迫使满足 `disjoint_zero` 的交替型恒为零，故该公理确能排除 Klein 瓶伪造；但可定向闭曲面上 `BKP.Singular.H1` 的 Poincaré 对偶构造尚未实现。

3. **主命题闭合**：`SurfaceClaim` 仍为未证 `Prop` 定义，尚未接入 §5–§6 的切开封帽、树近似与整格提升。

---

## 四、仅改变等价表述（形式不同但数学严格等价）

1. **奇异同调模型 `BKP.Singular.H1`**（[Singular.lean](../Lean/BKP/Singular.lean)）\
   `Triangle := {p : I × I // p.1 ≤ p.2}` 与标准二维单形仿射同胚，`face` 给出标准 $\partial_2$。代码先取 `ChainsMod = C₁ ⧸ B₁`，再定义 `H1 = ↥((ker ∂₁).map mkQ)`。由 `cycles_contain_boundaries`（$B_1 \le Z_1$）及同构定理 $\operatorname{im}(Z_1 \to C_1/B_1) \cong Z_1/B_1$，`H1 R X` 对**任意交换环 $R$** 与标准奇异同调 $H_1^{\mathrm{sing}}(X;R)$ 典范同构；`Path x x` 结合允许基点移动的 `free_homotopy` 与自由闭路 $\mathbb R/\mathbb Z \to X$ 的同调类完全一致。

2. **黎曼距离绑定、`ENNReal.toReal` 防坍缩与面积重标度**（[Target.lean](../Lean/BKP/Target.lean)、[AreaPositive.lean](../Lean/BKP/AreaPositive.lean)）\
   [AreaPositive.lean](../Lean/BKP/AreaPositive.lean) 第 92、568 行显示 `[IsRiemannianManifold 𝓘(ℝ, Plane) M]` 的 `out : ∀ x y, edist x y = riemannianEDist _ x y` 将 `MetricSpace M` 严格绑定为切丛黎曼速度积分下确界，杜绝了度量与张量脱钩。`⊤.toReal = 0` 陷阱在左端由 `ClosedGeodesic.rectifiable` 与 `positive` 封死，在右端由 `AreaPositive.surfaceArea_pos`（`0 < surfaceArea M`）封死。二维光滑黎曼流形上 `(π/4) * μH[2]` 等于黎曼面积；固定宇宙 `M : Type` 因紧流形可嵌入欧氏空间而不失一般性；`surfaceClaim_iff_normalized` 严格证明了面积归一化至 `modTwoRank M` 的等价性。

3. **接缝局部极小、半开交点计数与对角线极限**（[Target.lean](../Lean/BKP/Target.lean)、[Ball.lean](../Lean/BKP/Ball.lean)）\
   `circleGap s t = min |s-t| (1-|s-t|)` 在 $[0,1]$ 上恒等于引理 7 的 $\min_{n\in\mathbb Z}|s-t+n|$；紧光滑黎曼曲面上跨过 $0\equiv 1$ 的 `localMin` 排除基点折角，与常速光滑闭测地线等价。`Ball.hit`、`backHit` 以 `s < 1` 配合 `turn`，对**一切** `c : I`（含 `c = 0` 与 `c = 1`）精确给出 $\mathbb R/\mathbb Z$ 开半圈的无重计数，并由 `Slices.regular` 排除中心与对径点。`Ball.area_lower` 取对角线 $\eta = \varepsilon \to 0^+$ 与原稿累次极限 $\eta \to 0, \varepsilon \to 0$ 等价。

---

## 五、证据不足（定义位于限定只读范围之外的依赖符号）

受限于九个可读文件，以下直接影响命题语义的外部声明无法在源码内核实：

1. **`BKP.Assembly`**：对数函数 `L`（由 `claim_implies_bkp` 的常数 `185` 与 `log_conversion` 可推知应对应 $L_b = \log_2(2b)$，但未见定义）及分块组装 `Blocks`、`blocks`、`assembly_normalized`、`restore_area`（[Geodesic.lean](../Lean/BKP/Geodesic.lean) `hasShortBasis_of_block_loops`）。
2. **`BKP.Area`**：`finite_area`（`surfaceArea_pos` 排除 `μH[2] univ = ⊤` 的上游依据）。
3. **`BKP.Local` 与 `BKP.Intrinsic`**：`Intrinsic`、`riemannian_intrinsic`、`local_null_length`、`local_null_ball`（[Surface.lean](../Lean/BKP/Surface.lean) 内蕴性与短圈零同调的核心输入）。
4. **`BKP.Represent`**：`OptimalModTwoBasis`、`finite_H1`、`shortest_sum_basis`、`shortest_product_basis`（无法直接确认引理 6 第一步“任意类有单闭路代表”是否同时证明了 $\mathbb Z$ 系数，亦未见 `OptimalModTwoBasis` 内部定义）。
5. **`BKP.Skeleton`**：`LoopBasisWithin` 与 `core_from_balls`（[Ball.lean](../Lean/BKP/Ball.lean) `core_from_slices` 的结论谓词；无法直接确认其要求单条连续闭路 `Path` 还是奇异 1-链，以及总长不等式为 `≤` 还是 `<`）。
