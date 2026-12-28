# 关于同调基长度乘积对数上界稿件及 Lean 形式化接口的审稿报告

## 一、审稿对象与公式级核验范围

本报告独立审阅手稿 [bkp.tex](../bkp.tex)（第 1–7 节全文）及配套的四个 Lean 形式化文件：[Singular.lean](../Lean/BKP/Singular.lean)、[Target.lean](../Lean/BKP/Target.lean)、[Constants.lean](../Lean/BKP/Constants.lean) 与 [Assembly.lean](../Lean/BKP/Assembly.lean)。

### 1. 手稿公式级核验清单
以下公式与命题已完成逐项独立推导核验：
- **主结论与推论（§1）**：定理 1 式 `(1)`（`eq:main`）的 $\mathbb F_2$ 系数界 $\bigl(\prod_{i=1}^b \ell(\gamma_i)\bigr)^{1/b} \le 64 L_b \sqrt{A/b}$（其中 $L_r=\log_2(2r)$，$b\ge 1$）、$b\ge 2$ 时向自然对数常数 $185\log b$ 的换算、可定向闭曲面的 $\mathbb Z$ 系数强化，以及推论 2（`cor:pair`）横截单交简单闭测地线对乘积界 $64^2 L_{2g}^2 \frac{A}{2g}$。
- **图论加权短圈分解（§2）**：引理 2 式 `(2)`（`eq:graph`）的系数 $2L_r$、最小度 $\ge 3$ 连通分支的顶点数上界 $2r-2$、广度优先搜索深度 $h=\lceil\log_2 r\rceil$ 的围长矛盾 $1+3(2^h-1)>2r-2$，以及面向标记边的上三角限制映射导出整圈基。
- **距离控制随机树与切口周长（§3）**：引理 3 式 `(3)`（`eq:tree`）的距离支配 $d_T(p_i,p_j)\ge d_Y(p_i,p_j)$ 与加权周长界 $26H_m W$、二进频带期望秩和式 `(4)`（`eq:rank`）常数 $3H_m W$、多尺度细化几何级数倍增因子 $2$、边长 $4R$ 合成期望界 $24H_m W$，以及按树深度平移 $\phi>j\delta$ 分离嵌套与不可比子曲面边界的极限收敛。
- **封帽核心曲面与手术（§4）**：引理 4 式 `(5)`（`eq:sumcore`）长度和上界 $(32B+q)L_q$、极小基曲线上半径 $0<R\le 1/4$ 小球面积下界式 `(6)`（`eq:ball`）$\operatorname{area} B(x,R)\ge 2R^2$、封帽后欧拉示性数秩公式 `(7)`（`eq:rankcore`）$q=b-2k-l$、封帽面积估计式 `(8)`（`eq:area`）$32B\le 40b+17l$，以及 $(Y,g)$ 在 $q>0$ 时模二同调短程线 $\ge 1$ 的保持性。
- **横穿配对与全局组装（§5）**：子午收缩权积分界式 `(9)`（`eq:weight`）$W\le \frac{21}{10}b$、切口边界同调对偶式 `(10)`（`eq:dual`）、树加弦图总预算式 `(11)`（`eq:budget`）$56bL_b$、引理 5 交数配对式 `(12)`（`eq:incidence`）$[\Gamma_P]\cdot[D_e]=\mathbf 1_{e\in P}\pmod 2$、四分块基式 `(13)`（`eq:blocks`）、乘积和界式 `(14)`（`eq:pairsum`）$112bL_b^2+o(1)\le 128bL_b^2$，以及最终包络 $(60b+2l+q)L_b+o(1)<64bL_b$。
- **整系数提升与单交对（§6–§7）**：核部嵌入图补集连通化与分裂单射满射性、薄部三类候选表与层状极点集坐标式 `(15)`（`eq:laminar`）的行列式 $\pm 1$ 归纳证明、三阶分块相交矩阵行列式绝对值 $1$，以及 §7 乘积极小模二基中任意两测地线至多单交的角点缩短论证。

### 2. 依赖的外部标准定理
原稿证明隐式或显式调用了如下标准结果，调用条件均满足：
1. **Riemann 流形分析**：光滑函数在紧曲面上的余面积公式（Coarea formula）、有限维映射的 Sard 定理、正则水平集管状邻域的隐函数定理，以及一维区间上 Lipschitz 复合映射几乎处处导数置零性质（Rademacher / Stampacchia 引理）。
2. **测地线与紧性**：紧光滑 Riemann 曲面上单射半径严格为正、Arzelà–Ascoli 定理保证最短和/最短积模二基存在、非平凡自由同伦类中长度极小曲线必为无角点光滑闭测地线，以及测地线初值唯一性。
3. **代数拓扑与曲面拓扑**：光滑曲面相对于有限嵌入分段光滑一维子复形存在相容三角剖分、任意闭曲面（含不可定向曲面）上 $\mathbb F_2$ 相交配对的非退化 Poincaré 对偶与横截交点计数解释，以及可定向闭曲面上 $\mathbb Z$ 相交形式的反对称幺模性。

---

## 二、原稿 §2–§7 最脆弱环节检验与反例试探

### 1. §2 图论引理中的零权边容许性
在 §5 中，树根下方的最粗尺度节点满足 $U_{e_0}=Y$，其边界为空，故 $c_{e_0}=0$。核查 [bkp.tex](../bkp.tex) 引理 2 可见其条件为 $d_e>0, c_e\ge 0$，允许零权边；同时因 $[D_{e_0}]=0$，而 §5 所选标记边满足 $([\Gamma_i]\cdot[D_{e_j}])$ 在 $\mathbb F_2$ 上可逆，故零权根边绝不会被选为标记边 $e_j$，不存在退化除零或空分支抽样问题。

### 2. §3 共用随机源的量词耦合、$m=2$ 退化情形与无界权重
- **量词与三重点排除**：更新后的 §3 先通过有界余量内的独立常数平移并用 Fubini 固定确定性函数族 $f_1,\dots,f_m$，再对单一均匀排列与单一 $t\in[1,2]$ 取期望。由于期望具有线性性，式 `(4)` 对二进尺度求和及 $\widehat B_R\le \sum_{S\ge R}B_S$ 的逐样本累加均完全不需要不同尺度间的统计独立性。当 $k=1$（从而终端数 $m=2k=2$）时，不存在三个互异标号；此时任意三条互异水平线必有两条共享同一标号而处于不同尺度，由 $t\in[1,2]$ 知 $tR_j\ne tR_{j'}$，交集自动为空，无三重点结论依然成立。
- **奇异权重 $w=1/\sin\theta$**：$w$ 在帽极点集 $F$ 处发散，但在 $Y\setminus F$ 上正且连续，且 $\int_{\text{cap}} \frac{1}{\sin\theta} R_0^2\sin\theta\,\mathrm d\theta\mathrm d\varphi = \frac{a^2}{4}<\infty$。因全测度好集 $G_t$ 中的所有水平集均避开有限集 $F$，先对 $\min(w,N)$ 用余面积公式再令 $N\to\infty$ 单调收敛是严密的；固定正则样本后，紧水平集与 $F$ 保持正距离，故深度平移 $\phi>j\delta$ 在紧邻域内使用一致有界连续的 $w$ 进行控制收敛亦无漏洞。

### 3. §4 不可定向曲面上的球面积下界与反例试探
- **反例试探（细 Möbius 带加帽构造 $\mathbb RP^2$）**：设想将长为 $1$ 的核心闭测地线 $\gamma$ 置于宽为 $2\delta\ll 1$ 的平坦 Möbius 带中（其边界圆周长为 $2$），试图粘上一块周长为 $2$ 但面积极小的扁平圆盘使 $\operatorname{area} B(x,1/4)<1/8$。检验表明：扁平圆盘必将边界圆上对称点拉近，而 Möbius 带将边界圆上对径点拉近至 $2\delta$，两处配对必在四分点重合，从而产生一条横截穿过 $\gamma$ 一次、总长 $O(\delta)\ll 1$ 的闭曲线；因 $\mathbb RP^2$ 上 $[\gamma]\cdot[\gamma]=1\pmod 2$，该短圈在 $H_1(\mathbb RP^2;\mathbb F_2)$ 中非零，直接破坏“模二同调短程线 $\ge 1$”的前提（这与 Pu 等周不等式 $\operatorname{area}(\mathbb RP^2)\ge 2/\pi > 1/8$ 相印证）。
- **逻辑核验**：在任意不可定向闭曲面 $Y$ 上，$H_1(Y;\mathbb F_2)$ 仍是 $\mathbb F_2$-向量空间，最短和基元 $\gamma$ 依然简单且半长以内子弧实现环境距离。当光滑逼近水平集 $\{f=t\}$ 总长 $<1$ 时，每个连通分支 $C$ 模二同调为零；由于闭曲面上模二相交数无需定向性，纵使 $[\gamma]$ 自交为 $1$，仍有 $\#(C\cap\gamma)\equiv [C]\cdot[\gamma]=0\pmod 2$。结合两段开半弧各与水平集交奇数次，必有同一分支 $C$ 命中两段开半弧，推得周长 $\ge 4(t-\varepsilon)$ 与球面积 $\ge 2R^2$ 完全严密。

### 4. §5 不可定向曲面交数配对与 Lipschitz 投影圈
- **反例试探（克莱因瓶与单侧帽穿透）**：在克莱因瓶 $S$ 上取长为 $0.1$ 的双侧挠纤维圈 $\alpha_1$（在 $H_1(S;\mathbb Z)$ 中为二阶挠元，但在 $H_1(S;\mathbb F_2)$ 中非零），此时 $b=2, k=1, l=0, q=0$，切开封帽后 $Y\cong S^2$，横穿圈 $\Gamma_1$ 为单侧圈（$[\Gamma_1]\cdot[\Gamma_1]=1\pmod 2$）。核查式 `(13)` 的无关性证明可见：作者先将线性关系与 $[D_{e_j}]$ 配对，仅利用双侧割缝互不相交且双侧自交为零（$[\alpha_i]\cdot[\alpha_m]=0$），**从未假定** $[\Gamma_i]$ 自交为零。在 $l\ge 1$ 的一般不可定向曲面上，单侧割缝 $\zeta_j$ 不设终端也不加弦，其帽极点置于禁集 $F$ 中，挖盘后极点小圆二倍覆盖 $\zeta_j$ 而在 $\mathbb F_2$ 中消去，故式 `(10)` 对总边界 $D_e$ 恒成立；随后用 $\mathbb F_2$ 行列式多线性将 $D_{e_i}$ 替换为单个分支 $\beta_i$ 时，即便单个 $\beta_i$ 穿过单侧帽而附带 $[\zeta_j]$ 分量，行列式多线性展开依然有效。
- **赤道接触集细节**：子午收缩 $\pi_N$ 仅局部 Lipschitz；即使分段光滑曲线 $\partial U_e$ 与赤道 $\{r=0\}$ 发生无穷次相切，投影曲线仍是可求长的 Lipschitz 闭曲线，其变分弧长受 $c_e$ 控制，最后在自由同伦类中极小化仍可无损替换为光滑闭测地线。

### 5. §6–§7 整基提升与单交测地线对
- **薄部层状集幺模性（§6）**：作者按 $c_e\ge 1$（改取单侧落入 $A_e$ 的原割缝 $\alpha_j$，长度 $<1\le c_e$）与 $c_e<1$（取分离边界圆分支，由 $w\ge 1$ 及短程线估计保证在 $Y$ 中模二为零从而分离 $Y$）分流，巧妙避免了长边界圆携带核部同调而不分离 $Y$ 的隐患。由于引理 3 保证各树边边界两两无交，远离公共基点一侧的极点集与单点集 $\{p_j^+\}$ 构成层状族（嵌套或无交）。按包含序作单位下三角行消元后，残余集合两两无交，故每列至多含一个 $+1$ 和一个 $-1$（若 $p_j^\pm$ 同落入一个残余集则该项相消为 $0$），行列式必属 $\{0,\pm 1\}$；结合模二行列式为奇，严格推出行列式为 $\pm 1$。三阶分块相交矩阵中，尽管 $c_e<1$ 的投影代表元在 $S$ 上可能几何进入 $\operatorname{int} N$，但其整同调类属于原割缝子格 $M$，由代数相交的同调不变性知中间块与核部及自身的交数确为零。
- **对径双交排除（§7）**：在推论 2 证明中，若乘积极小模二基的两条简单闭测地线交于对径点 $x,y$，由测地线初值唯一性知二者在 $x,y$ 处绝不相切，故重组所得两圈在 $x,y$ 处均为严格非平角折角，圆化折角必严格缩短两圈长度并与极小性矛盾。

---

## 三、Lean 形式化文件核查

### 1. 定义忠实性与潜在“假设偷渡”审查
- **一维奇异同调（[Singular.lean](../Lean/BKP/Singular.lean)）**：完全忠实。代码未引入任何同调公理，直接以连续映射 $I\to X$ 张成的自由模 `Edges R X` 与标准二维单形三面交错边界 `face` 构造 `(ker boundary).map (boundaries R X).mkQ`，与标准连续奇异同调 $H_1^{\text{sing}}(X;R)$ 典范同构，并从零证明了自由同伦不变性 `free_homotopy`、逆向相消 `reverse` 及路径剖分拼接 `split_path`、`join`。
- **闭测地线、面积与模二主命题（[Target.lean](../Lean/BKP/Target.lean)）**：
  - `ClosedGeodesic` 要求 `path.length ≠ ⊤`、`0 < path.length`（防范 `ENNReal.toReal` 将 `⊤` 映为 `0` 的经典陷阱），并用周期圆距 `circleGap` 要求局部距离等于总长乘参数差；因 `circleGap` 跨越 $0$ 与 $1$，基点处的折角亦被严格排除。
  - `surfaceArea` 注意到 Mathlib 中 `μH[2]` 以直径平方定义而未乘圆盘等周因子，显式乘以 `Real.pi / 4`，在二维 Riemann 流形上忠实对应 Riemann 面积。
  - `HasShortBasis` 要求**同一组**闭测地线同时给出 `H1 F₂ M` 的 `Module.Basis` 并满足几何平均长度界；前置条件 `0 < modTwoRank M`（或 `2 ≤ modTwoRank M`）同时排除了 $S^2$（$b=0$）以及 Mathlib 中无穷维模 `finrank = 0` 的退化情形。
  - **核心风险点（`dist` 与 Riemann 度量张量的绑定）**：`ClosedGeodesic`、`surfaceArea` 与 `HasShortBasis` 的定义体仅使用 `[MetricSpace M]`，完全未直接引用 `RiemannianBundle`。命题的几何忠实性百分之百依赖于 `SurfaceClaim` 参数列表中的 `[IsRiemannianManifold 𝓘(ℝ, Plane) M]` 是否在当前 Mathlib 版本中强迫 `MetricSpace.dist` 等于 `RiemannianBundle` 诱导的测地距离。若该类型类未锁定 `dist = d_g`（例如允许在同一光滑流形拓扑上赋予分形雪花度量 $d_g^\alpha$ 或一般 Finsler 度量），则 `SurfaceClaim` 将退化为对非 Riemann 度量空间的伪命题，且 `surfaceArea` 中未加有限性保护的 `(μH[2] univ).toReal` 会将无穷 Hausdorff 测度静默截断为 `0`。
  - **覆盖范围边界**：[Target.lean](../Lean/BKP/Target.lean) 仅形式化了定理 1 的 **$\mathbb F_2$ 系数部分**，**未包含**可定向曲面的 $\mathbb Z$ 系数基命题与推论 2 的单交测地线对命题。

### 2. “已机械证明”与“仅陈述为命题/假设”的严格区分

| 模块文件 | 已完成机械证明的内容（无 `sorry`） | 仅作为命题定义或前置假设、未证明的内容 |
| :--- | :--- | :--- |
| [Singular.lean](../Lean/BKP/Singular.lean) | 连续奇异 `H1 R X` 构造、常值边为零、自由同伦不变性、反向边取负、任意子路径剖分与拼接同调等式 | 无几何未证项（纯拓扑代数基础已闭环） |
| [Constants.lean](../Lean/BKP/Constants.lean) | $L_b$ 单调性与正性、$H_m \le L_b$、$b\ge 2$ 时 $64L_b < 185\log b$、式 `(8)(9)(11)` 从几何输入到数值常数的代数推导 | 依赖未在本次审阅范围内的 `BKP.Start`；封帽面积、权重积分与图代价的几何上界作为定理入参假定 |
| [Assembly.lean](../Lean/BKP/Assembly.lean) | 保持乘积的配对几何平均替换、连接弧正容差 $\varepsilon$ 存在性（将 $112$ 升至 $128$）、Cauchy–Schwarz 包络 $20b-16l$、吸收核部提升误差 $+bL_b$ 后由算术–几何平均得 $64L_b$、面积缩放还原 `restore_area` | 各分块曲线长度向量 `X, Z, D, G` 的存在性、同调基性质及式 `(5)(8)(14)` 的几何输入均作为入参假定 |
| [Target.lean](../Lean/BKP/Target.lean) | `ClosedGeodesic.len_pos`，以及条件蕴涵定理 `claim_implies_bkp : SurfaceClaim → BKPClaim`（仅完成 $64L_b \to 185\log b$ 常数换算） | **`SurfaceClaim` 与 `BKPClaim` 仅被定义为 `Prop`，并未被证明**；原稿 §2–§7 的图分解、随机树、手术封帽、相交配对、整基提升在四文件中均无证明 |

---

## 四、按严重性排列的问题清单

1. **【中度 / 形式化接口风险】`Target.lean` 中度量空间与 Riemann 张量的耦合依赖外部类型类语义，且 `surfaceArea` 缺少有限性守卫**
   - `SurfaceClaim` 将 `[MetricSpace M]` 与 `[IsRiemannianManifold 𝓘(ℝ, Plane) M]` 并列作为类型类参数，而 `surfaceArea` 直接对 `μH[2] univ` 取 `.toReal`。必须确认所依赖的 Mathlib 版本中 `IsRiemannianManifold` 确实包含 `edist` 等于 Riemann 路径距离的公理（从而紧流形上 `0 < μH[2] univ < ⊤`）；即便如此，建议在 `HasShortBasis` 或 `SurfaceClaim` 中仿照 `ClosedGeodesic.rectifiable` 显式加入 `μH[2] (univ : Set M) ≠ ⊤`，消除 `ENNReal.toReal` 截断隐患。
2. **【中度 / 形式化范围说明】Lean 代码目前仅为“目标规范 + 末端常数组装”，不可表述为“主定理已形式化证明”**
   - [Target.lean](../Lean/BKP/Target.lean) 注释已诚实声明“定义一个命题不构成它的证明”，[Assembly.lean](../Lean/BKP/Assembly.lean) 亦声明几何输入仍需由曲面构造给出；但对外汇报时必须明确区分：Lean 仅验证了奇异 $H_1$ 的同伦性质、末端代数不等式组装及 $\mathbb F_2$ 主猜想的命题外壳，且未涵盖 $\mathbb Z$ 系数版本与推论 2，同时存在未审导入模块 `BKP.Start`。
3. **【轻微 / 手稿表述修润】§3 中 $m=2$ 时无三重点的理由及 §5 投影边界圈的可求长性**
   - [bkp.tex](../bkp.tex) 第 120 行写“For three distinct labels the joint image has measure zero in $\mathbb R^3$”，建议补半句说明当 $m=2$（即 $k=1$）时因任意三条水平线必含同标号不同尺度的两条而不相交，自动无三重点。
   - 第 214 与 222 行中，分段光滑边界 $\partial U_e$ 经局部 Lipschitz 映射 $\pi_N$ 投影后若与赤道发生无穷次相切，所得闭曲线为 Lipschitz 可求长曲线而非严格分段光滑曲线；虽不影响长度上界 $c_e$ 及第 284 行在自由同伦类中极小化为光滑闭测地线，点明“Lipschitz 闭曲线”更为严谨。

---

## 五、审稿判定与仍需核查的项

### 1. 直截了当的判定
- **手稿数学证明（[bkp.tex](../bkp.tex)）**：**通过（数学上成立）**。更新后的九页证明在 $\mathbb F_2$ 系数（含不可定向曲面与 $b=1$ 端点）、可定向曲面 $\mathbb Z$ 系数提升（定理 1，对应 BKP 猜想 1.6 与 3.2）及单交简单闭测地线对（推论 2，对应 BKP 猜想 3.9）上的逻辑链条完整，常数 $64\log_2(2b)\sqrt{A/b}$ 与 $<185\log b\sqrt{A/b}$（$b\ge 2$）全部核算无误，未发现可推翻主结论的数学漏洞。
- **Lean 形式化文件**：**部分工具链有效，主定理未证**。已审四文件对模二奇异同调的定义与末端常数代数组装无误，且 `Target.lean` 在 `IsRiemannianManifold` 正确绑定测地距离的前提下忠实表达了模二猜想，但核心几何与图论证明（§2–§7 主体）尚未在 Lean 中实现。

### 2. 仍需核查的项
1. **核查未读依赖模块 `BKP.Start`**：[Constants.lean](../Lean/BKP/Constants.lean) 第 3 行公开导入了 `BKP.Start`（提供了 [Assembly.lean](../Lean/BKP/Assembly.lean) 调用的 `pair_count` 与 `remaining_count` 等引理），需读取该文件确认其中不含任何自定义 `axiom`、`sorry` 或非标准类型类实例。
2. **核查当前 Mathlib 版本中 `IsRiemannianManifold` 的精确定义**：在对应 Mathlib 源码中核对 `IsRiemannianManifold 𝓘(ℝ, Plane) M` 是否严格等价于 `MetricSpace M` 的距离由 `RiemannianBundle` 路径积分长度诱导，并在 Lean 编译器下实跑 `lake build` 及 `#print axioms BKP.claim_implies_bkp`、`#print axioms BKP.assembly_normalized` 验证零额外公理通过编译。
3. **补齐完整猜想的 Lean 规范（若需完整覆盖定理 1 与推论 2）**：若形式化目标不仅限于模二猜想，还需在 `Target.lean` 中补充可定向类型类与 `HasShortBasis ℤ M` 规范，以及推论 2 中两条简单闭测地线几何横截单交的命题定义。
