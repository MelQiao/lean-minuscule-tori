# Phase 1 验收依据

[源端说明](PHASE1-FINAL-v3.md) · [三阶段与原文对照](V3-INPUTS.md) · [独立实例化](checks/Review.lean) · [错误投影对照](checks/Controlled.lean) · [冻结清单](checks/phase1.sha256)

验收以 [liuxiv:2612.0205v3](https://jihaoliu.org/abs/2612.0205v3/) 第 369–372、383–385 页为准。核对的 531 页 PDF 的 SHA-256 为 `ef953fb87d2bb01bd59d6856add26d6d4cc3dd1e76667cf235ea4e49ccf9aa90`。这是本次下载副本的哈希。作者站会在 PDF 内加入下载信息，其他副本的哈希可能不同，请核对页脚版本号和页码。

## 冻结版验收结果

2027 年 1 月 1 日（北京时间），源端按第 384 页三种逐权情形验收通过。独立副本从头编译 405 个主库模块，使用锁定的 Mathlib 依赖缓存。主库、干净副本和[冻结清单](checks/phase1.sha256)的 413 项逐一相符。清单的 SHA-256 为 `efa988c5f5c57a76c3933d6c75c76c8ff7c0c5f06fc903de3a36f44ec6c6ce94`。

| 项目 | [本次完整日志](verification-phase1-v3.txt) |
|---|---|
| 有限数据 | 重建数据块与源码一致。独立枚举 D₄ 的 24 个根、24 个权及 E₆ 的 72 个根、54 个权 |
| 逐项类型与公理 | 2,634 条显式声明，其中 1,882 条定理。含自动生成项，按模块合计检查 5,739 个常量条目，仅使用 `propext`、`Classical.choice`、`Quot.sound` 的子集 |
| 单模块内核重放 | 405/405。逐项比对调用、重放对象与成功记录，顺序和模块名均与 Lake 清单一致。主脚本退出码为 0 |
| 独立测试 | `Review` 的 6 条和 `Controlled` 的 11 条声明另行检查，两个测试模块分别重放成功 |

按 [Audit.lean](Audit.lean) 枚举各模块的 `constNames`，将 405 组名称合并去重后有 5,732 个不同名称。重复的 7 个条目来自不同模块自动生成的同名辅助定理，其类型和证明项分别相同。

这些数字统计整个主库，包含早期工作及保留的上游研究。主定理的导入依赖见下文。目标端使用独立的清单和日志。

## 哪些条件来自论文

| 输入 | 在 Lean 中的含义 | 此入口的边界 |
|---|---|---|
| Set-up 19.1，p.369 | X = C 是光滑、适当、连通的一维复概形。给定有限既约化晶体根系、基及与 D₄ 或 E₆ Cartan 矩阵一致的编号。η 是 Δ 在根数据上的作用 | `Numbered` 是矩阵相等条件。`Checked` 和 `LocalData` 对两张表已有证明。入口里的 h 表示检查证书，和论文里的 Hitchin 截面 h 含义不同 |
| Construction 19.3(1)，p.371 | U = C⁽ʰ⁾，V = C̃⁽ʰ⁾，Y = C̃ₕ。给定光滑适当的 Y、维数至多 1、f : Y → X、稠密开浸入 i : V → Y、非空有限覆盖 p : V → U，以及覆盖变换在两者上相容且保持 f | 使用给定模型。也可用 [model_of_open](CurveFromOpen.lean) 从稠密开覆盖和光滑模型延拓出 f 和作用。未将抽象变量直接定义成由任意 h 生成的对象 |
| Construction 19.3(1) 与 Lemma 19.4(2)，pp.371–372 | [RegularPart](CurveOpenModel.lean#L20) 要求 f⁻¹U 稠密、连通、覆盖 U，限制态射为 étale，且每个闭纤维上单传递 | 仅对正则开集使用。整性、f 有限满射由 [curves](CurveOpenModel.lean#L63) 推出 |
| Lemma 19.4(2)，p.372 | 对所有分歧点上方的 y，存在根 α，使得 g 固定 y 当且仅当 g = 1 或 g = sα | [ExactInertia](CurveConjugation.lean#L29) 与真实根反射一起使用。非平凡性由权作用推出。未输入分歧指数、惯性在参数上的符号或任何投影公式 |

[主入口](PhaseOneWeights.lean#L39)为 `Liu1912.Cartan.Based.Xmin.phase_one`。它允许更一般的群作用，只要求 Δ 中有元素实现表中指定的图自同构，以保证传递性。用于论文三例时，取论文的忠实保基作用 [Pinned](CurveMinPinned.lean#L18)。[三种实例化](checks/Review.lean)从 |Δ| = 2、3、6 和相应编号推出所需作用。D₄ 的 S₃ 还验证了同一作用中的换位。`integral_label_equivariant` 对整个半直积成立。

这些前提不会因为 Lean 只用三条标准公理而消失。根系、覆盖、连通性与稳定子的外部证明仍取自指定版本。本入口不依赖 p.384 用于有理点满射的上同调维数论证，也不重证 Lemma 19.4(3) 的亏格或整篇论证。

## 沿结论反查依赖

- [PhaseOneWeights](PhaseOneWeights.lean) 给出保持标号的唯一商同构和 `Liu1912.CurveScheme.SourceComparison`。[RegularPart.phase_one](PhaseOne.lean#L67) 构造后者，包含商的泛性质、光滑适当连通整曲线、有限满射、所有闭点的参数存在性以及逐点比较。另见 [quotient_curve](CurveQuotientProper.lean#L40)。
- 对指定 t 使用 [source_at](CurveAtPoint.lean#L69) 和 [specialize](CurveAllParameters.lean#L78)。[ForParameter](CurveAllParameters.lean#L38) 在同一底盘下给出全部上方点的 `Ordinary` 或 `Reflected`、两段完备环映射以及对应的 Weil 结论。分歧处只有穿孔盘进入 V。闭点不在正则开集内。
- [OrdinaryWeil 和 RamifiedWeil](CurveWeilAtPoint.lean) 包含表示存在性、实际局部张量代数上的唯一 `Generic` 表示 P、对任意全局 Weil 表示的坐标恒等式和赋值。表示来自 [exists_global](CurveWeilField.lean#L31)、[identify_ramified / identify_ordinary](CurveIdentify.lean) 和 [weil_at_ramified / weil_at_ordinary](CurveWeilAt.lean)。表示的定义只用通用可逆元在任意交换测试代数上给出的双射。
- 对上述同一个 P 和几何图应用 [三行推论](PhaseOne.lean#L109)。其中 `v` 是各商曲线点的 Laurent 坐标族，可由 `H.discs` 取得，改变它不改变 [valuation](CurveValues.lean#L33)。投影像指代数同态的像。阶数断言施于可逆代表元，避免把零级数误判成单位。[stalks](CurveStalkLabels.lean#L47) 还给出未完备局部环的极大理想等式。
- [realize_ramified / realize_ordinary](CurveIntegralOrders.lean) 给出同一个代表元在全部整格标号处的阶。[prescribed](CurvePrescribedMap.lean) 处理指定的局部函数。给定除子只确定代表元模单位的类。
- [pullAt_move 与 divisor_move](CurveQuotientMove.lean) 处理同一底点不同上方点。[transport_square](CurveSquareChange.lean#L41) 允许同时换点和换参数。[transport_ramified / transport_ordinary](CurveWeilMove.lean) 在两套实际泛点表示之间唯一搬移同一亚纯函数的 Weil 点。

## 对抗性检验

1. [Controlled.lean](checks/Controlled.lean) 选 D₄ 表中编号 1 的简单反射和编号 0、20 的一对固定相反权，均从零编号。把恒等元的这两份坐标同时乘以 t = u²，仍满足惯性等变，所有角色乘积仍为 1，但两份上拉阶从 0 变为 2。`excludes_shift` 用逐投影条件排除这个错误。[Review.lean](checks/Review.lean) 检验编号 0 的反射和 D₄、E₆ 各一对相反权。
2. [swap_without_generic](CurveProjectionSwap.lean#L32) 同时改动张量积分解和投影，可以逃过只检查局部读数的办法。入口同时检查 [Generic](CurveCanonical.lean#L35) 在原张量上的等式，固定了标号。
3. [no_deck_independence](CurveSignDependence.lean#L53) 保留指定 g 的必要性。固定底参数不等于固定上方符号。以上两份额外诊断按需单独导入。

独立数学审查和独立 Lean 审查均使用隔离上下文的 AI 子代理。这些检查不代表作者或外部同行认可。三种群的特化、反例及重新检查的日志分别保存在 [Review.log](checks/Review.log) 和 [Controlled.log](checks/Controlled.log)，不计入主库声明数。

## 复验方法

在项目根目录使用 elan 管理的 Lean 4.36.0 和 Python 3.9 以上，Mathlib 固定为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。下列命令检查冻结文件、取得依赖、编译主入口，并对两个独立测试分别编译、核对公理和重放。

```sh
set -e
shasum -a 256 -c checks/phase1.sha256
lake exe cache get
lake --wfail build PhaseOneWeights
export OUT="$PWD/.lake/usage"
mkdir -p "$OUT"
for name in Review Controlled
do
  head -n 1 "checks/$name.log" | shasum -a 256 -c -
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -R checks -o "$OUT/$name.olean" "checks/$name.lean"
  lake env sh -c 'LEAN_PATH="$OUT:$LEAN_PATH" leanchecker --verbose "$1"' sh "$name"
done
```

仅编译 [PhaseOne](PhaseOne.lean) 需要 186 个项目模块。包括整格权和完整群作用的 [PhaseOneWeights](PhaseOneWeights.lean) 需要 213 个。两者都不导入 Hitchin 底、主三元组或由这些结果重建覆盖的模块。主库其余 192 个模块保留并参加全量回归，不属于 `PhaseOneWeights` 的导入依赖。冻结文件共 413 项，含 405 个主库模块、生成的 Audit.lean、三个 Python 文件、工具链与 Lake 配置及许可证。

```sh
python3 -B verify.py
```

全量流程重建权表、核对有限根数据、以警告为错误编译所有模块，然后在独立文件中逐一执行 `#check` 和 `#print axioms`。还对项目模块自动生成的常量递归检查公理，允许集合为 `propext`、`Classical.choice`、`Quot.sound`。最后逐个启动 `leanchecker --verbose` 并检查对应模块的重放确认。主库的重放范围是本项目模块，依赖使用锁定版本的预编译缓存。

## 与社区工作的关系

[Goldbach 第 19 节目录](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/207fb3cf78e8f1c46b4f494da9125cb5bfa25fb8/lean/Conjectures/LanglandsBridges) 按提交 `207fb3cf78e8f1c46b4f494da9125cb5bfa25fb8` 核对。相对[规划时版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cfce8a2ffdd2c5cd719cd50bfa6eeb017cde7a28/lean/Conjectures/LanglandsBridges)，目录内 Lean 文件从 2,808 个增至 2,822 个，旧文件的 Git 对象均未改变。按路径筛查新增项，再对相关文件定向核对。

[Part 2](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/207fb3cf78e8f1c46b4f494da9125cb5bfa25fb8/lean/Conjectures/LanglandsBridges/V219Part2RegularDiscAndReflectedTorus.lean) 和 [Part 4](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/207fb3cf78e8f1c46b4f494da9125cb5bfa25fb8/lean/Conjectures/LanglandsBridges/V219Part4CameralCoverAndMinusculeGenus.lean) 涉及反射、稳定子等前提。[Part 13](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/207fb3cf78e8f1c46b4f494da9125cb5bfa25fb8/lean/Conjectures/LanglandsBridges/V219Part13ReflectionKernelRelations.lean) 已有核的格论修正。[Weil 限制挠子等价](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/207fb3cf78e8f1c46b4f494da9125cb5bfa25fb8/lean/Conjectures/LanglandsBridges/BridgeWeilRestrictionTorsorEquivalence.lean) 处理相邻问题。本次贡献限定在几何曲线到同一个 Weil 表示的逐权投影、阶数与选择相容性。检索不能排除不同命名或未公开的同题工作，不主张首创。
