# 从泛点中心化子到局部商群 Qₓ

[原文第三版](https://jihaoliu.org/abs/2612.0205v3/) · [第 383–384 页](https://jihaoliu.org/pdf/2612.0205v3.pdf#page=383) · [源端说明](../PHASE1-FINAL-v3.md) · [主定理](PhaseTwo.lean#L59) · [非分歧计算](TargetPsiLetter.lean#L93)

**结论有明确的泛点前提。** 固定原文的泛点中心化子、Construction 19.3(3) 给出的分裂及标号相容性后，Lean 在源端已经构造的同一个点 c、同一套完备局部坐标上，识别全部几何角色的零阶子群和商群 Qₓ。此结论不需要 ψₓ 或源端环面到目标环面的态射。另给第 384 页泛点态射在一条基余角色上的限制，即可计算非分歧处指定函数的像。若 ψₓ 满足代表元下降等式，还可推出其生成元公式。

## 从哪里开始读

取 F = ℂ(C)，H = ℂ(C̃ₕ)，E = ℂ(Cₕ)。记 M 为对偶群的整根格，X = Homℤ(M, ℤ) 为余角色格。主定理 `Liu1912.Cartan.Based.Xmin.phase_two` 先固定泛点数据，再对每个闭点 x、每个给定的底参数 t 应用 [phase_one](../PhaseOneWeights.lean#L39)。[Joint](TargetJoint.lean#L46) 中源端和目标端使用同一个上方点和同一个完备环同构 dc。目标嵌入 H → L [等于 dc 对应的函数展开](TargetCharts.lean#L52)。只在穿孔邻域的泛点使用分裂。

| 情形 | 在同一套坐标上得到的结论 |
|---|---|
| [非分歧](TargetResult.lean#L33) | Qₓ ≃ X。对每个稳定子点 a，像在 χ ∈ M 上的值是 ord χ(a)。任意一阶参数 z 经 λ 的像在该同构下给出 λ。代码的 `L` 在此直接表示 ℂ((t))。 |
| [简单分歧](TargetResult.lean#L59) | K = ℂ((u²)) ⊂ L = ℂ((u))。源端的反射 s 也是目标角色上的惯性作用。Qₓ 同构于已有模型的 `b.Q disc`，即等变角色赋值点群模去所有角色阶为零的子群。每个代表元的类均由这条同构送到相应的模型类。 |

两条同构的唯一性均相对于指定的读数条件。分歧处用 ordᵤ 读数，限制到 K 时为底域阶的两倍，零阶判据不变。

## 输入和证明分界

| 输入 | 数学含义及用途 |
|---|---|
| [Phase 1 的曲线与根数据](../PHASE1-AUDIT-v3.md) | 同一个 f、商曲线和标号。通用定理还列出极小权生成 X 的 `spanP`。给定相应编号后，[span_D4、span_E6](../CurveMinSpan.lean#L50) 已证明这一条件。 |
| [Centralizer](TargetCentralizer.lean#L51)，p.383 | 给定环境群及中心化子的 Hopf 坐标代数 G、A，截面 φ 和各测试代数上的作用，以及 A 表示稳定子函子的条件。对每个测试代数，包含映射单射，像恰为固定 φ 的点。A 的余交换性来自 Tₕ 为环面。 |
| [Normalization](TargetNormalized.lean#L42)，pp.371–372 | 给定 Cartan 嵌入及泛点的 τ。引用由内自同构诱导、把 τ 送至 φ 的环面同构存在唯一。只要求在 H 的代数闭包上有共轭元，分裂同构本身定义在 H 上。`J.split` 为该同构在坐标环上拉回的逆。 |
| [ByLabel](TargetCurve.lean#L36)，pp.371–372 | 取 Construction 19.3(3) 的泛点特例。两个标号给出相同的商曲线泛点态射时，诱导相同的余角色。只涉及 H 上固定 F 的自映射。 |

**应用到论文时，以上数据必须来自同一个 h。** 具体要取 φ = f₋ + h，作用为原文的伴随作用，Cartan 嵌入使用同一钉扎，τ 取自同一覆盖的泛点。Lean 对给定数据验证以下推导，未从 h 构造这些数据，也未由类型本身保证几组数据一定来自同一个 h。这里没有重证 Lemma 19.2(3) 的整点交公式或 Construction 19.3(3) 的外部证明。

1. [rational](TargetCentralizer.lean#L99) 把环境群中 φ 的稳定子与换基后 A 的有理点作群同构。在选择局部分裂之前，按[全部几何角色的单位条件](TargetLocal.lean#L54)定义零阶子群并取商。
2. [all_characters](TargetCharacters.lean#L84) 证明换基后每个几何角色唯一对应一个格单项式。[rootCharacters](TargetLattice.lean#L71) 把整根格与消去所有 Rel 的整数角色同构，避免把放大后的有限表当成整基。选 L 的代数闭包，分歧处它[同时是 K 的代数闭包](TargetGeometric.lean#L57)。[exists_dominating](TargetOrder.lean#L36) 给出支配幂级数环的赋值环。[zero_order](TargetOrder.lean#L51) 比较延拓赋值的单位条件和 Laurent 阶，适用于非零元素。[ramified_direct](TargetGeometric.lean#L49) 比较直接换基和经 L 换基的判据。
3. 从相同的几何标号及 Phase 1 的惯性等式推出[所有角色上的共轭公式](TargetCurve.lean#L77)，再对零阶子群取商。换点 c ↦ gc 时，新点的 χ 对应旧点的 g⁻¹χ，见 [change_on_roots](PhaseTwo.lean#L40)。[cocharacter_move](TargetChange.lean#L30) 在取阶前证明余角色随源端的同一参数代换搬移。这一步未包含任意商类和 ψₓ 的全部换点交换图。

## 第 384 页的非分歧计算

给定泛点 Weil 限制的表示 S，另给原文态射在坐标环上的拉回 μ ∶ A → S。[SendsOne](TargetAnchor.lean#L63) 要求存在一条泛点坐标轴 δ，并给出 μ 沿它的限制。δ 由 [Weil 通用可逆元](TargetLetter.lean#L81) 在实际 ℓⱼ⁎ ∶ E → H 上的读数指定，第 i 项为变量，其余为 1。限制公式是原文 [λᵢ] ↦ λᵢ 的泛点含义。这一条轴的存在和限制公式是输入。μ 的 Lean 类型为代数同态，本阶段将该环面群态射作为输入。

- [single_image](TargetAnchor.lean#L94) 用传递性和标号相容性，从上述一条轴得到所有非分歧标号上的点值。[prescribed_class](TargetPsiLetter.lean#L93) 对 λc 处任意指定的一阶参数，构造其余点均为 1 的函数及 Weil 代表元 q，证明除子为 λc，且 q 经 μ 诱导的点在 Qₓ ≃ X 下恰为 λ。此处完全没有使用 ψₓ。
- [ordinary_at_joint](TargetPsiLetter.lean#L147) 再对任意满足代表元等式 ψₓ(div q) = [q ∘ μ] 的同态推出 ψₓ(λc) = λ。方括号表示点 q 与坐标环映射 μ 的复合所给稳定子点的商类。这个定理未断言这样的 ψₓ 已经存在。

**后续证明。** [Phase 3](../Phase3/README.md) 已从泛点数据构造 μ，对两种情形的任意代表元证明角色乘积公式、单位下降和商类一致性，并把模型的满射及核公式 (19.12) 传回几何 ψₓ。上文列出的额外输入只用于 Phase 2 的中间定理。

## 如何排除错误的识别

[TargetDirection](TargetDirection.lean#L17) 在 D₄ 上验证，同时取负与全部简单反射、图自同构生成元交换。因此单靠等变性无法固定正负。固定 J 后，对一阶参数的点取逆会读得 −λ ≠ λ。三阶图自同构的 0 → 3 → 1 → 0 还区分了作用与逆作用。若连 Cartan 标识与 μ 一起反向，检验本身不能排除该情形，故必须使用上述同一套原文数据。

独立数学审查和 Lean 审查均由隔离上下文的 AI 子代理完成。审查分别核对了原文、作用方向、整数格、代表元等式和实际调用。这些记录不代表作者或外部同行认可。社区工作以[已有查重记录](../PHASE1-AUDIT-v3.md)及 [Goldbach Part 2](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/207fb3cf78e8f1c46b4f494da9125cb5bfa25fb8/lean/Conjectures/LanglandsBridges/V219Part2RegularDiscAndReflectedTorus.lean#L147-L205) 为参照。这里只报告上述条件性推导，不主张首次证明。

## 复验

2027 年 1 月 1 日（北京时间），[31 项冻结文件](target.sha256)与父项目 413 项均逐项核对。复用父项目及 Mathlib 的构建缓存，在独立副本中从头编译 26 个目标模块。[全量日志](verification-target-v3.txt)记录了 181 条显式声明（含 104 条定理）的类型和公理、471 个内核常量（含自动生成项）的公理检查以及 26 次单模块重放。全部通过，脚本退出码为 0。公理限于 `propext`、`Classical.choice`、`Quot.sound`。

从仓库根目录运行。子项目复用父项目的锁定依赖。全部目标模块合计引用 214 个父项目模块，较 `PhaseOneWeights` 的依赖只多出 [CurveMinSpan](../CurveMinSpan.lean)。先独立检查两份清单，`verify_target.py` 自行核对父项目并打印目标文件的哈希。

```sh
set -e
shasum -a 256 -c checks/phase1.sha256
lake exe cache get
lake --wfail build PhaseOneWeights
cd Phase2
shasum -a 256 -c target.sha256
mkdir -p .lake
test -e .lake/packages || ln -s ../../.lake/packages .lake/packages
lake --wfail build PhaseTwo TargetDirection
python3 -B verify_target.py
```

[调用示例](checks/Use.lean) 仅导入 `PhaseTwo` 和 `TargetPsiLetter`。[words_use](checks/Use.lean#L49) 保留 μ、`SendsOne` 和 ψₓ 的代表元等式，用加法性得到任意整数权组合的非分歧公式 ψₓ(m_c) = ∑ mλ λ。[branch_use](checks/Use.lean#L118) 不需要这三项输入，直接在共同代数闭包上取得分歧商群同构。两条声明已[单独编译和重放](checks/Use.log)，不计入子项目的模块统计。在 Phase2 目录执行以下命令可复验。

```sh
set -e
head -n 2 checks/Use.log | shasum -a 256 -c -
export OUT="$PWD/.lake/usage"
mkdir -p "$OUT"
lake env lean -DwarningAsError=true -R checks -o "$OUT/Use.olean" checks/Use.lean
lake env sh -c 'LEAN_PATH="$OUT:$LEAN_PATH" leanchecker --verbose Use'
```

目前 `C.Local` 和 `C.Q` 默认提供的是 `AddGroup` 实例。需要交换律时，可分别用 `C.rational` 和 `C.compare` 的单射性传回。两条应用不依赖额外实例。
