# Phase 3 的数学边界和复验依据

[结论摘要](README.md) · [第三版原文](https://jihaoliu.org/abs/2612.0205v3/) · [源端审计](../PHASE1-AUDIT-v3.md) · [目标端审计](../Phase2/README.md)

核对范围为第三版第 369–372、383–385 页。验收止于命题 19.13 第二步的局部计算和 (19.12)。所用 531 页副本的 SHA-256 为 `ef953fb87d2bb01bd59d6856add26d6d4cc3dd1e76667cf235ea4e49ccf9aa90`。作者站的下载注记可能使其他副本哈希不同，引用时核对页脚版本。

## 1. 怎样把论文数据带入 Lean

用 F = ℂ(C)、H = ℂ(C̃ₕ)、E = ℂ(Cₕ) 表示三个函数域。M 是对偶群的整根格，余角色格 X = Homℤ(M, ℤ)。代码中 `X` 也用作底曲线变量，`Y` 表示 C̃ₕ，`y` 对应上方点 c，`c : Numbered …` 表示 Cartan 编号证书。用 `Lattice P` 表示论文的 X，`Integral P` 表示 Xmin。

| 论文位置 | 明确保留的输入 | 由项目推出 |
|---|---|---|
| Set-up 19.1，p.369 | 复根数据、基、[Cartan 编号](../CurveMinRoots.lean#L94)、忠实保基的图自同构作用及相应群阶条件 | [local_D4、local_E6](ArrowCases.lean#L37) 使用已经核验的整格生成、表和标架。D₄ 入口用 3 整除群阶，E₆ 用 2 整除群阶 |
| Construction 19.3(1–2)，Lemma 19.4(2)，pp.371–372 | [正则开集和光滑适当模型](../CurveOpenModel.lean#L20)、稠密开浸入、有限覆盖与相容的群作用。每个分歧点上方的[稳定子](../CurveConjugation.lean#L29) 恰为 1 与一个根反射 | [Phase 1](../PhaseOneWeights.lean#L39) 构造商曲线、点与轨道、几何除子、Weil 限制、局部投影、平方参数及阶数 |
| 命题 19.13 开头，p.383 | [Centralizer](../Phase2/TargetCentralizer.lean#L51) 及 Hopf 代数条件。指定环境群、截面、各测试代数上的作用，给定稳定子函子的表示及单射 | 在实际稳定子群中读点。用[全部几何角色的零阶条件](../Phase2/TargetLocal.lean#L27) 定义 T⁰ₕ,ₓ，进而取商 Qₓ |
| Construction 19.3(3)，pp.371–372 | [Normalization](../Phase2/TargetNormalized.lean#L42) 给定 Cartan 嵌入、泛点的 τ 和由内自同构诱导且把 τ 送至 φ 的唯一分裂条件。[ByLabel](../Phase2/TargetCurve.lean#L36) 要求同一几何标号给出相同泛点余角色，包含固定 F 的 H 上自映射的相容性 | [Phase 2](../Phase2/PhaseTwo.lean#L59) 识别角色、惯性及商群。Phase 3 从这些泛点数据推得整条源环面态射及其局部读数 |

对论文取 φ = f₋ + h、作用为伴随作用，曲线、编号、钉扎、τ 及泛点数据须相互匹配。Lean 量化的是满足上述条件的数据。其类型本身既没有从任意 h 产生这些对象，也不检验给定的作用一定是那一套伴随作用。`ByLabel` 是实质性泛点前提，只处理单条余角色。它不包含任意局部代表元的乘积等式、单位下降、ψₓ 或 (19.12)。

## 2. 沿证明链反查

**量词顺序。** [LocalStep](PhaseThree.lean#L40) 先证明源端 Weil 表示存在。给定中心化子、归一化分裂和标号条件后，对任一这样的表示 W 证明存在唯一 μ。接下来对每个闭点 x 取得上方点和底参数存在性，并对每个给定参数、每个上方点给出两支结果和 [ChoiceLaw](ArrowChoices.lean#L47)。[over_closure](ArrowClosed.lean#L49) 把 W、μ、坐标、[公共代数闭包](../Phase2/TargetGeometric.lean#L57)、[支配赋值环](../Phase2/TargetOrder.lean#L36) 和 ψₓ 一起取出。这样可以直接检查局部比较里的全称条件有实例。

**泛点态射。** S 表示 Weil 限制的坐标环，A 表示目标中心化子的坐标环。几何态射从源到目标，拉回 μ 从 A 到 S。[curve_sheets](ArrowCurve.lean#L40) 用一个辅助非分歧点检验标号给出的泛点分裂 $H\otimes_F E \simeq \prod_{\lambda}H$。[curve_fixed](ArrowCurve.lean#L72) 证明下降所需的不变元条件。[generic_arrow](ArrowGeneric.lean#L95) 对泛点的通用单位逐标号取像并相乘，由标号置换不变性及[张量积下降](ArrowDescent.lean#L50) 得到 μ。这里没有指定局部 ψₓ。

[Defines](ArrowLaw.lean#L32) 要求在每个交换 F 代数上保持乘法，并在每条基余角色上实现 [λ] ↦ λ。[axes_exist](ArrowSheets.lean#L108) 产生所需的轴。[recover_product](ArrowUnique.lean#L47) 将通用单位分解为各轴的乘积，反向从这两个条件恢复坐标环上的乘积等式。故 [prepare](ArrowData.lean#L77) 中的 `Over` 是已推导的中间结论。更换表示代数时，[same_unit](ArrowPresentations.lean#L29) 在取商前就比较相同张量单位的像，[same_map](ArrowPresentations.lean#L53) 在相同局部几何识别下比较 ψₓ。

**先比较点和角色，再处理除子。** [Presentation](../CurveRead.lean#L23) 的 `e` 给出张量积与局部亚纯函数的对应，`σ` 给出标号坐标，两者被实际拉回约束。[Generic](../CurveCanonical.lean#L35) 固定其在函数域上的作用。[specialize_monomial](ArrowSpecialize.lean#L37) 以同一个上方点在穿孔形式邻域的泛点展开。分歧时没有在分歧闭点套用正则半单分裂。[ReadsAll](ArrowGeometric.lean#L67) 的顺序是每个几何角色先取得唯一格元素，然后对所有源端代表元成立。分歧处，[monomial](ArrowMonomial.lean#L63) 和 [gives_transfer](ArrowTransfer.lean#L46) 将原坐标模型的环映射识别为 μ 在 K 上的换基。

**几何下降。** 代码中的 [image](ArrowGeometric.lean#L28) 在点上作 q ∘ μ，再嵌入环境群的稳定子。[Induced](ArrowInduced.lean#L35) 只要求对所有 q 有 ψₓ(div q) = [image μ q]。[regular_units](ArrowOrder.lean#L66) 用上面的同一 `e` 和 `σ`，证明正规单位的每个拉回都零阶。[unique_descent](ArrowInduced.lean#L45) 用取阶满射、群律和单位条件下降。此定义和证明均未输入坐标模型的 ψ。

**两支的满射与核。** [非分歧](ArrowOrdinary.lean#L75) 用全部分裂坐标和整数标架构造原像。[分歧](ArrowTransfer.lean#L66) 用与反射相容的标架和已证明的局部等变截面，再沿实际点同构传回。[split_square](ArrowSplitSquare.lean#L65) 和 [branch_square](ArrowBranchSquare.lean#L60) 在每个代表元上交换，分别调用[非分歧阶数](../CurveValuation.lean#L43)和[分歧阶数](../CurveRealization.lean#L47)。[compare](ArrowSquare.lean#L45) 随后才对所有除子得到交换式。通过[整格重标号](../CurveIntegralQuotient.lean#L79)，两支均得到 `ψ.ker = (value P).ker.map δ`。此处 `map` 取子群的像。

**选择相容性。** [AtParameter](ArrowParameter.lean#L53) 在分歧时覆盖 t 的每个上方平方根。[move_word](ArrowRebase.lean#L72) 把上方点和权同时沿 g 移动，对应 (19.11)。[transport](ArrowTransport.lean#L74) 对同一几何函数芽比较取阶。[move_ambient](ArrowNaturality.lean#L51) 和 [Compatible](ArrowNaturality.lean#L64) 先在实际中心化子点上逐坐标代换，再识别零阶子群和唯一的商同构。[Realizes](ArrowRealized.lean#L56) 的确包含满射和核公式。它由两支局部结论[导出](ArrowRealized.lean#L76)，仅在后续选择比较中使用。

## 3. 对抗审查与反例

- [UseFibre](checks/UseFibre.lean#L58) 证明每个标号都有原文要求的单点函数，且对任何合格函数，给出同一个 Weil 代表元 q 的实际函数拉回、阶和 ψₓ 商类。第 384 页的角色乘积由 `ReadsAll` 作用到这个 q 得到。普通点只有一个一阶分量，分歧固定权为一个二阶分量，交换权为两个一阶分量，其余分量等于 1。
- [wrong_lift_test](ArrowLift.lean#L33) 用被交换的两个权之差给出零除子，但它的权和非零。若把“存在关系提升”改成“任意提升都是关系”，这个例子会直接推翻该说法。
- [correcting_pair](checks/Correction.lean#L29) 从相邻简单根和权表出发，通过反射归纳取得 β、λ′。二者分别满足 ⟨β,α∨⟩ = −1、⟨α,λ′⟩ = 1。[correct_lift](checks/Correction.lean#L90) 令 d = [λ′] − [sαλ′]，证明 δ_c(d) = 0 且 v(d) = α∨。对每个 m 取 z = −⟨β,v(m)⟩，便有 ψₓ(m_c) = 0 当且仅当 v(m − zd) = 0。若成立，⟨α,v(m)⟩ = 2z。
- [kernel_from_trace](checks/Correction.lean#L159) 在根数据与稳定子条件下，仅用除子标号满射和 [TraceFormula](ArrowWeights.lean#L45) 的零像判据重推核等式。[branch_parameter](checks/UseFibre.lean#L120) 把它用于实际纤维，忽略 `Compared` 中的核字段。这个调用测试接收整个 `BranchConclusion`，其中已经打包核结论。独立于核字段的推导是前一个引理。
- [swap_test](ArrowExchange.lean#L56) 构造某个交换对上的 (u, −u) 和 (−u, u)，用一个具体角色区分两点。[review_swap](checks/ActualSwap.lean#L57) 将该例传到实际中心化子。存在两个代表元，在每套纤维局部坐标下有相同除子，对每个容许的赋值扩张有相同商类，但取商前中心化子点不同。这解释了为什么仅检查阶数或最终的核会漏掉错误的坐标识别。
- [same_map_both_signs](ArrowSigns.lean#L45) 保持底参数和赋值环不变。不同的两张上方坐标分别把 u 和 −u 送至幂级数变量，所得 ψₓ 在所有除子上严格相等。

## 4. 与相邻工作的分界

Goldbach 已合并 [@sesame7 的格论证明，PR #16483](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/16483)。[固定版本的 Part 13](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/163138d5d871cc4c5b57e18c5f2012fd44bb7589/lean/Conjectures/LanglandsBridges/V219Part13ReflectionKernelRelations.lean#L5-L17) 使用抽象权格、反射、配对与轨道投影，证明反射判据等价于存在同除子的关系提升。我们早期的 [Table.correct](../Divisors.lean#L68) 也已有格论修正。

这次的增量是把同一泛点态射在局部的几何点、角色拉回、取阶及商类逐一关联，并在该几何除子群上使用核判据。复查了 [Goldbach 公开目录](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/163138d5d871cc4c5b57e18c5f2012fd44bb7589/lean/Conjectures/LanglandsBridges) 和[先前列出的相邻工作](../PHASE1-AUDIT-v3.md)。检索不能排除异名、未公开或此后新增的工作。这里不主张首次证明。

局部等变截面不提供整体有理点的截面。本项目在这一步没有使用 Tsen 或 Steinberg 来证明局部满射，也没有核验那些文献中的完整证明。未重证 Lemma 19.2(3) 的整点交公式。本文没有推出整体有理点满射、泛点核环面的描述、(19.13) 或全部命题。

## 5. 冻结和复验

2027 年 1 月 1 日（北京时间），使用 Lean 4.36.0，Mathlib [fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。命令见[复验](README.md#复验)。脚本拒绝主库源文件与 Lake 注册清单不一致、审计文件过期、声明漏查、额外公理及缺少对应模块的重放确认。

| 范围 | 检查记录 |
|---|---|
| 冻结前提 | [Phase 1](../checks/phase1.sha256) 的 413 项与 [Phase 2](../Phase2/target.sha256) 的 31 项逐一核对。两组清单哈希已固化在 [verify_arrow.py](verify_arrow.py) |
| [Phase 3 主库](arrow.sha256) | 37 个模块，134 条显式声明，其中 98 条定理、34 个定义、2 个缩写。含自动生成项共 428 个内核常量 |
| [应用与反例](checks/examples.sha256) | 另有 3 个模块、7 条定理，连同自动生成项共 48 个内核常量。[测试日志](checks/verification-examples.txt) |
| [从源码构建](checks/build-from-source.txt) | 从解压的源码建立空项目构建目录，复用 Mathlib 等外部依赖的缓存。实际编译 214 个源端、24 个目标端及 37 个本阶段模块，共 275 个。依据 import 闭包、构建记录和产出的 .olean 文件名交叉核对 |

两次独立的主库验证从空的 Phase 3 构建目录开始，复用已核对的早期项目构建缓存。[主日志](verification-arrow-v3.txt) 与[独立复验日志](checks/verification-peer.txt) 都包括严格构建、逐条 `#check` 和 `#print axioms`、按模块枚举内核常量及各模块单独执行 `leanchecker --verbose`。两次主库均 37/37 通过，另列的附加测试均 3/3 通过。两组脚本均以退出码 0 结束。允许的公理只有 `propext`、`Classical.choice`、`Quot.sound`。两次附加测试日志逐字相同，保留一份。前两阶段和 Mathlib 不计入本次逐模块重放。对比两次主库和一次从源码构建，三份单独的主库审计输出逐字相同。

独立 AI 数学审查和 Lean 复验分别核对了原文、箭头方向、零阶子群、标号及参数选择、核公式和测试。审查也检查了 `Induced`、`unique_descent` 对坐标模型的依赖，以及 `at_parameter` 和 `Realizes` 的先后关系。此处报告代码验证和审查结果，不代表作者采纳或外部同行评审。

| 清单或输出 | SHA-256 |
|---|---|
| `arrow.sha256` | `bd61983224d1c03d7c9a84b3794f32d30b181ed0deb67f70c5f3ae20a3b99d4f` |
| `checks/examples.sha256` | `ae567984ede11a82bc648a0d0c9d1a44025e30634c00187d69857b3b90a7c0b6` |
| 仅 `Audit.lean` 的输出 | `ff448aa480e6ab190f82d4f0aa5118b42bfd96e3b3824695772787bfee613412` |
