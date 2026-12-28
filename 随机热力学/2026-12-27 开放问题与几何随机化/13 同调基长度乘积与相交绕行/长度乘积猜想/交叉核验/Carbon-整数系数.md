# 第 6 节整数系数部分的形式化数学审查与极简引理链

本次审查严格基于 [bkp-expanded.tex](../bkp-expanded.tex)（§6）与 [FullTarget.lean](../Lean/BKP/FullTarget.lean)、[CoreIntegral.lean](../Lean/BKP/CoreIntegral.lean)、[Lattice.lean](../Lean/BKP/Lattice.lean)、[LatticeGraph.lean](../Lean/BKP/LatticeGraph.lean)、[Germ.lean](../Lean/BKP/Germ.lean)、[JumpRank.lean](../Lean/BKP/JumpRank.lean)、[SeamRank.lean](../Lean/BKP/SeamRank.lean)、[IntersectionSeam.lean](../Lean/BKP/IntersectionSeam.lean)、[IntersectionHomeomorph.lean](../Lean/BKP/IntersectionHomeomorph.lean)、[Singular.lean](../Lean/BKP/Singular.lean)。以下明确区分**已读现状**、**原稿风险与循环证据**、**最省证明量的数学推导与新建议**及**待补接口**。

---

## 一、已读代码库对第 6 节代数与拓扑骨架的覆盖现状

现有代码已消除了原稿中三项沉重的代数拓扑负担：
1. **模二降维与“同一批闭测地线双基”已完全闭合（无需普遍系数定理）**：[CoreIntegral.lean](../Lean/BKP/CoreIntegral.lean) 的 `change_coefficients` 仅用道路连通空间的锚定连接弧将奇异边闭合成圈，直接构造保 `loopClass` 的约化同态 $T : H_1(X;\mathbb Z) \to H_1(X;R)$，证明任意整基均约化为 $R$-基；由此 `free_basis_at_modTwoRank` 在仅假设 `[Module.Free ℤ (H1 ℤ X)]` 与模二有限维时自动推出 $\operatorname{finrank}_{\mathbb Z} H_1(X;\mathbb Z) = \mathrm{modTwoRank}\,X$。[FullTarget.lean](../Lean/BKP/FullTarget.lean) 的 `common_basis_iff` 进而保证：只要找到满足长度界的整基闭测地线族，它自动同时是模二基（省去了原稿第 959 行再用 $K\bmod 2$ 非退化做二次检验）。
2. **整交形式无需预证幺模性（省去整系数 Poincaré 对偶）**：原稿第 957 行由 $K = P^{\mathsf T}K_0 P$ 推出 $|\det P|=1$ 时依赖固定基下整交矩阵 $K_0$ 的幺模性。而在 [Lattice.lean](../Lean/BKP/Lattice.lean) 的 `coordinates_unit` 中，由整数乘法 $(\det X)^2 \det\Omega = \det K = \pm 1$ 直接利用 $\mathbb Z$ 的可逆元性质同时迫使 $\det X = \pm 1$（顺带导出 $\det\Omega = \pm 1$）。同理，厚核端 `CoreIntegral.intersection_unit_of_duals` 仅由图圈与补集横截圈的上三角单位对角配对直接导出厚核块 $\det J = \pm 1$，**在 $S$ 与 $Y$ 上均完全不需要预先证明整交数非退化或幺模**。
3. **面合并、全幺模层状行列式与分块拼接已就绪**：`CoreIntegral` 在不剖分补域的前提下完成了删边合并至补集连通（`connected_reduction`）并用图引理一步给出三角对偶整基（`integral_core_free`，省去原稿单独取生成森林的步骤）；`Lattice` 与 `LatticeGraph` 已完整证毕层状差集矩阵全幺模（`laminar_totallyUnimodular`，含行列式为 $3$ 的非层状反例）、原缝本原格判据（`primitive_of_duals`，且主拼接定理 `certificate_integral_classes` 直接对全空间做分块行列式，甚至无需单独抽出本原格直和项）以及切开秩与开嵌入自然性（`SeamRank.Common.rank`、`IntersectionHomeomorph.surfaceForm_open`）。

---

## 二、原稿风险、接口细节与潜在循环的具体证据

1. **禁止循环的红线（不能用 `integral_core_free` 反证整同调无挠）**：`CoreIntegral.integral_core_free`（第 1215 行）的图输入仅是**模二满射** $H_1(D;\mathbb F_2) \twoheadrightarrow H_1(X;\mathbb F_2)$，必须靠输入假设 `[Module.Free ℤ (H1 ℤ X)]` 才能将对偶给出的整系数分裂单射升级为整满射。若 $H_1(X;\mathbb Z)$ 含有奇挠（如 $\mathbb Z^q \oplus \mathbb Z/3\mathbb Z$），任何取值于无挠群 $\mathbb Z$ 的交数都会自动消灭奇挠，此时整分裂单射与模二同构可同时成立而整映射不满射！故证明 `[Module.Free ℤ (H1 ℤ X)]` 时**绝不可只从模二满射图出发**，必须另取一张无长度约束但**整系数满射**的细网图。
2. **原稿两处隐式调用二维三角剖分的瓶颈**：
   - 原稿 Lemma 19（第 857 行）为证一般短测地网图 $Q$ 的补域模二边界在 $Y$ 中零同调（对应 `CoreIntegral.Regions.FaceNull` 第 329 行及 `null_of_triangles` 第 731 行），对可能含柄、多边界及任意度顶点的 $Y \setminus Q$ 做了相对三角剖分；
   - 原稿 Lemma 20（第 904 行）为证短树边分离圈 $C \subset \partial U_e$ 投影回 $S$ 的整系数展开式（对应 `LatticeGraph.certificate_integral_classes` 第 271 行的精确向量等式 `hβ`），对带角紧子曲面 $\overline{U_C} \setminus \bigcup D_\varepsilon(p)$ 取整系数基本二链并沿 $\Pi$ 推前。
3. **符号与反对称假设对齐风险**：
   - `LatticeGraph.certificate_integral_classes` 的 `hβ` **不含逐候选 $\pm 1$ 自由符号**：原稿第 911 行选定避开基点 $o$ 的连通片 $U_C$ 后，候选圈 $\Pi \circ C$ 必须定向为与 $\partial U_C$ 一致（若相反须取 `Path.symm`，不改弧长），且正负极点 $(p_j, m_j)$ 须固定使绕极点小圆投为 $+[\alpha_j], -[\alpha_j]$；
   - `Lattice.pairing` 的中间对角块恒为 `0`（第 573 行），而所选 $\beta_i$ 是诸 $[\alpha_j]$ 的整线性组合；这要求整交形式 $\omega_S$ 严格满足**交替性 $\omega_S(x,x)=0$** 与反对称性 $\omega_S(x,y) = -\omega_S(y,x)$，不能只满足不对称的局部横截读数。

---

## 三、最省证明量的无三角剖分引理链（核心推导与新建议）

利用现有 `Intersection.Potential`（在 `Intersection.lean` 中**已对任意交换环 `R` 含 `ℤ` 多态形式化**！）与已编译的模二对偶，可用纯一维奇异链与局部势走通全部整系数输入：

### 第一环：由定向二形式与 `Potential X ι ℤ` 直接构造有向穿缝泛函 $\Phi_c$
设光滑紧连通曲面 $X$ 满足 `SurfaceOrientable X`（存在处处非零连续二形式 $\mathrm{vol}$）。对任意有向光滑简单闭曲线 $c$（`Seam.Loop X`），由 $\mathrm{vol}(\dot c, n) > 0$ 唯一固定法向正侧（即 `sign = 1` 的全局双侧管带 `Tube.Band c`）。在开覆盖 $\{U_0 = X \setminus C_c\} \cup \{U_{\mathrm{tube}}\}$ 上取 $\mathbb Z$ 值局部势：在管带正侧取 $1 \in \mathbb Z$，在 $C_c$ 及管带负侧取 $0$，在 $U_0$ 上恒取 $0$。两图在正负侧开集上差为局部常数 $1$ 或 $0$，满足 `Potential.shifts`，故直接给出整线性泛函
$$\Phi_c := P_c.\mathrm{functional} : H_1(X;\mathbb Z) \longrightarrow \mathbb Z.$$
由已有的多态定理 `Potential.count_jumps`（取 $R = \mathbb Z$），避开 $c$ 的路径读数为 $0$，正（负）向单次横穿 $c$ 的跃变为 $+1$（$-1$）。

### 第二环：用小凸球覆盖网导出 `[Module.Free ℤ (H1 ℤ X)]`（无三角剖分、无 UCT）
1. **整系数满射细图与免剖分整面零边界**：取 `local_null_ball ℤ` 半径 $r>0$（半径 $<r$ 球内一切闭路在 $H_1(X;\mathbb Z)$ 中为零）。用有限个直径 $<r/2$ 的小测地三角形（或凸测地多边形）$T_1,\dots,T_m$ 的内部覆盖紧面 $X$，对边集之并应用 `lem:segments` 细分得嵌入测地图 $D_0$（`Drawing`）。一方面，任意基点闭路按 Lebesgue 数细分为小弧后均可经径向短弧同伦到 $D_0$ 的闭走步（误差圈落在半径 $<r$ 球内故整同调为零），结合 `CoreIntegral.loops_span ℤ` 知 $H_1(D_0;\mathbb Z) \twoheadrightarrow H_1(X;\mathbb Z)$ **整系数满射**。另一方面，$X \setminus D_0$ 的任一连通分支 $U_f$ 不碰 $\partial T_k$，由连通性必有 $U_f \subseteq \operatorname{Int} T_k \subset B(x_k,r)$；按 $\mathrm{vol}$ 定向每个顶点扇区所得整面边界 $\partial^{\mathbb Z} U_f \in D_0.\mathrm{graph}.\mathrm{cyclesZ}$ 全落在单个可缩球 $B(x_k,r)$ 内，故在 $H_1(X;\mathbb Z)$ 中恒为 $0$！
2. **整系数面合并与自由性**：对 $D_0$ 将 `CoreIntegral` 的 `remove_until_connected` 系数由 $\mathbb F_2$ 换为 $\mathbb Z$：只要某边 $e$ 两侧分属不同分支 $U_a \ne U_b$，则 $\partial^{\mathbb Z} U_a$ 在 $e$ 上的系数为 $\pm 1 \in \mathbb Z^\times$，消去该边严格保持**整系数满射**直至补集 $X \setminus D_s$ 连通。在连通补集内为 $D_s$ 的 `weighted_cycle_basis` 标记边闭合小横截弧并圆化角点为光滑单圈 $\delta_{m_j}$，用第一环的泛函族 $(\Phi_{\delta_{m_j}})$ 求值得上三角对角 $\pm 1$ 矩阵，证得 $H_1(D_s;\mathbb Z) \to H_1(X;\mathbb Z)$ 亦单射，从而 $H_1(X;\mathbb Z) \cong H_1(D_s;\mathbb Z) \cong \mathbb Z^r$ **自由无挠**！

### 第三环：由嵌入图单圈基张成全局交替整交形式 $\omega_X$
因 $D_s$ 是嵌入图，其基本圈基 $P_1,\dots,P_r$ 均为平面拓扑单圈；在顶点小圆盘内按 `lem:simple` 圆化（固定圆盘外弧段保 `loopClass ℤ`），即得由**有向光滑简单闭曲线**组成的整基 $\sigma_1,\dots,\sigma_r$（规避了 $\mathbb Z$ 上一般生成集未必含基的陷阱）。仿照 `IntersectionBasis.form`，由基延拓定义 $\omega_X([\sigma_i]_{\mathbb Z}, v) := \Phi_{\sigma_i}(v)$。对任意两条有向光滑单圈 $c,d$：将 $c$ 在凸球内折线化，将 $d$ 沿双侧管带法向微移至一维 Sard 正则水平 $d_u$（$[d_u]_{\mathbb Z}=[d]_{\mathbb Z}$）：当 $c=d$ 时 $d \cap d_u = \emptyset \implies \Phi_d([d]_{\mathbb Z})=0$；一般情形有限个横截交点处由 $\mathrm{vol}(\dot c,\dot d) = -\mathrm{vol}(\dot d,\dot c)$ 逐点反号，经 `count_jumps` 得 $\Phi_c([d]_{\mathbb Z}) = -\Phi_d([c]_{\mathbb Z})$。由双线性从基 $\{\sigma_i\}$ 推至全空间，即得 $\omega_X$ 交替、反对称，且对一切光滑单圈满足行公式 $\omega_X([c]_{\mathbb Z},\cdot)=\Phi_c$ 及 `LocalCrossings`。

### 第四环：免三角剖分补齐厚核图 `FaceNull` 与分离圈整展开 `hβ`
1. **厚核短图 $Q$ 的模二 `FaceNull`（直接复用已编译的 `surfaceForm_nondegenerate`）**：对 §6.1 中一般短测地网图 $Q \subset Y$（其补域未必落在小凸球内），要证每个分支 $U_f$ 的模二边界 $z_f \in H_1(Y;\mathbb F_2)$ 为零，只需用 `IntersectionSection.marked_section` 为 $Y$ 的任一同调泛函取同时避开 $Q$ 的有限顶点集且与 $Q$ 各测地边横截的对偶圆族 `Contours`。沿每条对偶单圈 $\gamma$，指示函数 $\mathbf 1_{U_f}(\gamma(t)) \in \mathbb F_2$ 仅在横穿 $U_f$ 单侧边界边时跳变 $1$，绕闭路一周总跳变为 $0 \pmod 2$，故一切泛函在 $z_f$ 上为零，由 `surfaceForm_nondegenerate` 立即得 $z_f = 0$！
2. **分离性、`Laminar` 与整系数公式 `hβ` 的一维上边缘证明**：对树边边界单圈 $C \subset Y \setminus F$（$\ell_g(C)<1 \implies [C]_{\mathbb F_2}=0$），分段光滑折角单圈仍满足拓扑局部两侧 `Intersection.Sides`：若 $Y \setminus C$ 连通则闭合小横截段得模二交数 $1$ 矛盾；对 $Y \setminus C$ 的任一连通分支 $A$，由 `Sides` 局部半盘包含性知 $C \cap \overline A$ 在连通集 $C$ 中既开又闭且非空，故 $C \subseteq \overline A$，在任一点局部两侧处迫使 $Y \setminus C = U_C \sqcup V_C$ 恰有两片（不交分离圈由此直接满足 `Lattice.Laminar`）。最后取 $H_1(S;\mathbb Z)$ 的光滑单圈整基 $\sigma_1,\dots,\sigma_b$（经微扰与缝 $\alpha_1,\dots,\alpha_k$ 有限横截）：将 $\sigma_i$ 沿穿孔帽的子午线拉回并延拓至极点，成为 $Y$ 上的奇异一链 $Z(\sigma_i)$，其零维边界恰为 $\partial_1 Z(\sigma_i) = \sum_{j=1}^k \Phi_{\sigma_i}([\alpha_j]_S)([p_j^-]-[p_j^+])$。$C$ 与 $Z(\sigma_i)$ 在 $Y \setminus F$ 内的有向横穿数，沿 $C$ 用拉回势 $P_{\sigma_i}\circ\Pi$ 读出恰为 $\Phi_{\sigma_i}([\Pi\circ C]_S)$；沿 $Z(\sigma_i)$ 各弧段用全局阶跃函数 $\mathbf 1_{U_C} : Y \to \mathbb Z$ 读出则伸缩消去内点、仅剩极点边界值 $\pm\mathbf 1_{U_C}(\partial_1 Z(\sigma_i)) = \pm\sum_{j=1}^k (\mathbf 1_{p_j^+\in U_C}-\mathbf 1_{p_j^-\in U_C})\Phi_{\sigma_i}([\alpha_j]_S)$。因 $\{\Phi_{\sigma_i}\}_{i=1}^b$ 在自由模 $H_1(S;\mathbb Z)$ 上分离点（配对矩阵对 $\delta_{m_j}$ 可逆），必要时将 $C$ 反向（`Path.symm`）即严格证出 `hβ`！

---

## 四、通向 `FullTarget.IntegralSurfaceClaim` 待补的具体清单

按上述路线，连接现有模块还需补齐以下四项工程接口：
1. **定向向封帽面的传递**：由 `SurfaceOrientable M` 先经 `ActualSeam.oriented_count` 得单侧缝数 $l=0$（从而 $q+2k=b$），再沿 $2k$ 个双侧管带将原曲面二形式与半球帽二形式拼为 `SurfaceOrientable Y`。
2. **第一至三环的实现**：实现双侧单圈的整势泛函 $\Phi_c$、小凸球细网图的整系数面合并以给出 `[Module.Free ℤ (H1 ℤ S)]` 与 `[Module.Free ℤ (H1 ℤ Y)]`，并输出交替整交形式 $\omega_S, \omega_Y$（含共同内点开嵌入等式 $\omega_S(I u, I v) = \omega_Y(J u, J v)$ 以将厚核幺模块 $J$ 经 `CapRoutes` 整系数提升传回 $S$）。
3. **短测地网图 $Q$ 的 `Drawing` 与 `Regions` 组装**：将 `lem:net` 的边集经 `lem:segments` 细分为 `Drawing`，结合第四环的对偶消去给出 `FaceNull`，接入 `CoreIntegral.integral_core_free`。
4. **候选列表与整系数单圈测地化**：对 $c_e \ge 1$ 树边接入 `Lattice.split_list_sum`，对 $c_e < 1$ 树边接入第四环的分离圈 `Laminar` 与 `hβ`，连同穿越圈在弦上的单次有向交数 `hu` 一并喂入 `LatticeGraph.certificate_integral_classes`，最后对选出的 $b$ 条闭路逐一应用整系数单圈最短闭测地线存在定理（原稿 `lem:min` 的 $R=\mathbb Z$ 版本）及 `basis_product_of_blocks`。
