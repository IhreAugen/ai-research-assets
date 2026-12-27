# 有限时间分辨率下的熵产研究　检索与复核记录

**记录截至 2026 年 12 月 27 日。** 本目录的推导属于独立研究草稿。检索覆盖了相关标题、摘要、部分论文全文及交叉引文，未完成引文数据库的穷尽检索。下文的「未找到」只表示所核对的来源没有给出同一组条件下的相同结论。论文的优先权、可发表性和最终正确性仍须同行独立判断。

## 一　先分清问题

| 需要知道的量 | 可用信息 | 对应结果 |
|---|---|---|
| 连续稳态过程的物理熵产 | 已知连续动力学 | [Da Costa 和 Pavliotis](https://doi.org/10.1088/1751-8121/acdf98) 的路径相对熵框架 |
| 同一部等间隔录像背后最低和全部可能的连续熵产 | 精确的全状态转移核及时间间隔 | [频闪反演稿](stroboscopic.pdf) 定理 1 |
| 仅凭负自协方差证明最低耗散 | 一个有界实向量信号的均值、方差及单滞后相关 | 频闪反演稿命题 1 |
| 区分因额外整圈引起的混叠 | 另有准确记录的可变采样间隔，等间隔转移核先验已知 | 频闪反演稿定理 2 |
| 时间离散使录像上的相对熵损失多少 | 正反转移比及其短时变化 | [曲率与绕数稿](sampling_geometry.pdf) 定理 1 至 3 |
| 直接在一条记录上看见上述损失有多难 | 三帧、中间帧条件概率比、已标定转移比 | 曲率与绕数稿定理 4 至 5 |

两篇关注不同的信息。知道整张核有时足以推断真实耗散的下界，即使该核本身正反向完全相同。知道真实生成元时，观察过程所保留的相对熵仍然可以低于物理熵产。

## 二　与频闪反演最接近的来源

1. [Bauer、Seifert 与 van der Meer，J. Phys. A 58, 125001 (2025)](https://doi.org/10.1088/1751-8121/adbc52)，另见[预印本讨论段](https://arxiv.org/pdf/2412.15642#page=14)。他们区分了重建和热力学推断，讨论有限状态频闪测量。当前稿件的对象是紧流形上的空间局部椭圆扩散。有限状态网络的高效搜索问题依然存在。
2. [Hansen 与 Scheinkman，Econometrica 63, 767 (1995)](https://doi.org/10.2307/2171800) 讨论连续时间模型的混叠与识别。事先限定连续动力学满足详细平衡时，谱对数给出唯一生成元。本次问题允许连续模型不可逆，也允许观测到的核非正规。
3. [Baake、Baake 与 Sumner，Embedding of reversible Markov matrices](https://arxiv.org/abs/2511.22800) 研究可逆矩阵嵌入与负实特征值。本文加入空间局部性后，负谱的偶重数尚不足以刻画可嵌入性。检验例是平坦二维环面上的热核接空间反演，参见频闪反演稿第二节。
4. [Skinner 与 Dunkel，PNAS 118, e2024300118 (2021)](https://doi.org/10.1073/pnas.2024300118) 研究相容模型的最低耗散。[Dechant 等，PRL 131, 167101 (2023)](https://doi.org/10.1103/PhysRevLett.131.167101) 讨论相关时间的热力学约束。[Raux、Maier 与 Seifert，PRE 114, 054139 (2026)](https://doi.org/10.1103/h28h-g7g7) 及 [Ma、Zhang 与 Gu 的预印本](https://arxiv.org/abs/2611.38858) 研究相关不对称性。[Zheng 的预印本](https://arxiv.org/abs/2612.03519) 从谱流出发约束耗散。本次有界信号的负自协方差在反演下保持不变，故可用于正反统计完全对称的录像。
5. [Shapiro 与 Silverman，J. Soc. Ind. Appl. Math. 8, 225 (1960)](https://doi.org/10.1137/0108013) 给出非规则采样解除混叠的早期工作。当前统计问题是在已给定单滞后核的条件下，面对可选的紧群运动，精确选中可能熵产标签所需的额外过渡观测数。

**检索方向。** 使用过的检索词包括 “embedding problem Markov semigroup generator diffusion identifiability”、 “stroboscopic entropy production diffusion”、 “nonreversible multidimensional diffusions low frequency estimation”、 “negative autocorrelations Markov entropy production bounds”、 “irregular sampling aliasing entropy production” 及其变体。交叉核对了预印本记录、出版页面与 Crossref 元数据。书籍、一般分析定理与讲义链接详见 [strobe_refs.bib](strobe_refs.bib)。

**最应该独立复核的部分。**

- 非正规核的短时比较。按特征值模长截取累计广义特征空间，再取相邻累计空间的正交差。行列式等式在商空间上成立，无须把正交差当成不变子空间。用 Lidskii 定理只计全部非零特征值，允许闭线性张成的正交补存在。局部极限由 Hilbert–Schmidt 误差和同一热迹首项控制。无须断言非正规核的特征向量构成基。
- 热迹依据为 [Ludewig 的强短时展开](https://doi.org/10.1007/s10455-018-9630-4)，可直接对照[原文定理 1.1 和 3.1](https://arxiv.org/pdf/1607.05152)。紧流形上的 Laplace 型算子允许一阶非自伴扰动。覆盖空间用到的算子则是自伴半有界的 Schrödinger 算子。
- 完全相同的采样核可能有无界的连续熵产集合。精确反演不是数值稳定性定理。保留衰减率小于 $B$ 的模态需分辨量级 $e^{-TB}$ 的谱，并控制对噪声敏感的非正规不变子空间。弱破缺例子显示精确最低耗散甚至可以不连续。
- 紧群统计下界允许自适应选间隔。上界依靠有限维忠实表示与各简单理想的伴随表示，以及中心的特征标。频率间隔属于 $2\pi\mathbb Z$，不同熵产数值的间距本身可以很小。零维群无需额外观测。用单个固定共轭类的有限维覆盖数，再对可能相交的各类求和，可避开随轴向网格产生的假对数因子。
- 把同一结论搬到非紧空间会遇到明确反例。二维 Ornstein–Uhlenbeck 例子在固定滞后给出完全相同的核，却有不同的各向异性噪声。在包含奇宇称速度的模型中负位置自相关也可以出现在平衡，须重写物理时间反演。

## 三　与曲率和绕行最接近的来源

1. [Qian 与 Wang，Commun. Math. Phys. 206, 429 (1999)](https://link.springer.com/article/10.1007/s002200050712) 已经给出流形上稳态扩散的环流分解。还可参阅 [Jiang 和 Sun 的时间周期推广](https://arxiv.org/abs/2612.00712)。[O’Byrne 与 Cates](https://doi.org/10.1088/1742-5468/ad8f2b) 研究几何时间反演与涡度二形式。将二形式与整体周期并列起来刻画不可逆性有充分的既有依据。
2. [Mahault、Tang 与 Golestanian，Nat. Commun. 13, 3036 (2022)](https://doi.org/10.1038/s41467-022-30644-6) 处理拓扑涨落关系。本次计算关心无法观察路径绕数时，比较正反端点概率会少多少熵产。需要走完整一圈和两种走法各走半圈，布朗作用量相差四倍。
3. [Cisneros、Fakhri 与 Horowitz，J. Stat. Mech. 073201 (2023)](https://doi.org/10.1088/1742-5468/acdce6) 研究时间粗化下的耗散时间尺度。[Nartallo-Kaluarachchi 等](https://doi.org/10.1088/1742-5468/ae4f7d) 研究用离散状态 Markov 链逼近扩散，另有[勘误](https://doi.org/10.1088/1742-5468/ae76ff)。本研究保持空间分辨率，直接取精确扩散半群的离散时刻，未用离散网格动力学代替连续过程。
4. [Das 与 Manikandan，Commun. Phys. 9, 237 (2026)](https://doi.org/10.1038/s42005-026-02667-8) 研究短时流的熵产定位，[Cheng、Bao 与 Hou 的预印本](https://arxiv.org/abs/2604.25749) 提出多时刻信息的层级重建。本次三帧分数要求两个滞后的精确概率比。三帧分数的相对方差代价只涉及这个分数本身，不含标定过程。
5. [Nowak、Sjögren 与 Szarek](https://doi.org/10.1016/j.matpur.2018.10.002) 提供球面热核的精确公式与一致上界。[Ludewig](https://arxiv.org/pdf/1607.05152) 的强展开负责非共轭短路上的相对误差。底流形上没有直接在割点处套普通单支展开，先提升到覆盖空间分别处理两支。

**检索方向。** 包括 “entropy production time resolution finite sampling diffusion”、 “entropy production vorticity short time expansion”、 “winding entropy production ring KL sampling”、 “coarse time irreversibility diffusion trajectory”、 “conditional fluctuation theorem hidden entropy”、 “Brownian motion on a circle entropy production finite observation”、 “heat kernel cut locus entropy production” 等。针对 $U(2)$、球面热核以及局部涡度二形式另作专门搜索。主要论文链接和出版信息见 [geometry_refs.bib](geometry_refs.bib)。

**最应该独立复核的部分。**

- 端点相对熵与路径相对熵的条件分解是标准恒等式。新推导集中于三帧的三角形极限及其对应的速率系数、非零周期最短环控制的指数、分支层的普适一维积分、长记录极限与弱驱动交叉。没有在所核对的来源中找到完整覆盖该组结果的定理。
- 局部律采用 $|F|^2=\sum_{i<j}F_{ij}^2$ 和噪声协方差 $2D\,dt$。混用全矩阵 Frobenius 范数或另一种噪声约定会使因子 2 错位。稳态速度对任意坐标需先降指标。
- 绕行指数只要求闭而非恰当的驱动。幂次和系数增加了横向 Hessian 非退化条件。两类最短圈同时出现时，较高维的极小集主导。只有所有主导圈有同一个绝对亲和力时，才可直接从第二矩和第一矩之比恢复它。
- 稀有极限用正转移核的扰动及谱隙证明。三帧区间共用边界。概率比在割点附近的一致有界性由局部展开与分步拼接控制，避免假设独立采样。$y^{-5/4}$ 是选用 $\psi(r)=r-1+e^{-r}$ 后的小跳幂次，并非任意采样函数的普适指数。
- 弱局部驱动下，短时幂级数的一般余项不足以和指数小项比较。需要参数导数的相对控制、不同典型路径集合的分离和 Girsanov 测度变化的矩估计。相关证明放在英文稿附录 D。

## 四　复现实验与交付边界

两篇均保留英文 REVTeX 研究稿、可重新编译的文献库、矢量图、中文解读、离线 CPU 脚本与精简数值记录。未填写未经授权的作者署名、单位、资助、期刊投稿或接收信息。两个脚本显式关闭 GPU，设置 BLAS 等数值库线程上限为 4。运行环境记录在 JSON 文件内。脚本可在各自当前文件夹下从头生成数据和图，不依赖原始检索缓存。

| 核查对象 | 材料 | 数值证据的界限 |
|---|---|---|
| 负相关下界、随机时钟混叠、有限傅里叶投影、非紧反例 | [脚本](verify_strobe.py) 与 [数据](strobe_checks.json) | 有限维测试与模拟只检验相应公式，无法证明无限维谱收敛率或一般实验可达性 |
| 局部涡度、整数绕数交叉、环上三帧积分、弱转动的不同交叉点 | [脚本](verify_geometry.py) 与 [数据](geometry_checks.json) | 热核求积与网格加密验证测试点的一致性，未构造全参数区间的严格数值误差界 |

若作为 Physical Review E 或 Physical Review Research 候选稿，优先检查两个问题。第一篇最值得审查观测算子精确已知这一理想条件对实验解释的影响，第二篇最值得审查在稀有端点标定转移比的额外代价。两篇都可以先在驱动圆环或转子上进行独立检验，再评估实验选题。
