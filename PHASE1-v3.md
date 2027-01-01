> 历史记录。本页只描述最初 32 个模块的仿射结果。新的[几何入口](PHASE1-FINAL-v3.md)及其[输入和验证](PHASE1-AUDIT-v3.md)已经取代本页的验收口径。

# 第三版第 384 页 · 从仿射商的完备化到源端标准投影

[第三版原文](https://jihaoliu.org/abs/2612.0205v3/) · [与社区工作的关系](PHASE1-AUDIT-v3.md#与社区工作的关系) · [分歧总定理](CompletedSource.lean#L57) · [非分歧总定理](CompletedSource.lean#L87) · [验证记录](verification-v3.txt)

## 这次证明了什么

在 Proposition 19.13 的 Step 2 中，先在 Cₕ 上取除子，再沿 C̃ₕ → Cₕ 拉回。模型中的第 j 个坐标怎样对应沿 c′ ↦ j c′ 拉回的实际函数？为什么它的阶恰好是原系数的两倍或一倍？

在下述有限正规仿射模型和相容的完备局部环坐标下，两条结论都已由 Lean 推出。旧版分歧接口接受给定的分裂坐标同构。本次从仿射投影及 Weil 限制的表示性质构造这个同构，并证明每个生成元的像。两条总定理都不需要预先给出轨道标签、局部域直积分解、各点的阶、逐权拉回倍率或惯性等变公式。

| x 上方的情形 | Cₕ 的点 | 局部因子的像 | 原系数为 m 时在上层的阶 |
| --- | --- | --- | --- |
| 非分歧 | 每个权一个点 | 底域 | m |
| 简单分歧，反射固定 j | 单元素轨道 | K = ℂ((u²)) | 2m |
| 简单分歧，反射交换 j 和 j′ | 两权共用一个点 | L = ℂ((u)) | 两个投影各 m，互为共轭 |

m 可为任意整数。固定权处的简单极点拉回成二阶极点。交换对只有一个除子系数，两个投影各有一阶极点。局部环单位的阶为零。非分歧代码复用类型 `L` 表示底域。

**须区分两条映射。** 分歧分支已经要求 C̃ₕ → C 的底盘与上层坐标按 t = u² 相容。由此证明的逐权倍率属于 C̃ₕ → Cₕ。完备化时 Cₕ → C 的素理想分解重数也另行保留，没有把该重数当作逐权倍率或支撑上的除子系数。

## 如何从曲线的仿射模型走到点与除子

设 A、B 为底曲线和上层覆盖的仿射环，G 对应 W ⋊ Δ，I 对应极小权集合。D = (∏ⱼ B)ᴳ 是对角作用的不变代数，p 对应 x，c 是 B 中其上方的点。以下各步保留同一条仿射投影 D → B。

1. **第 371–372 页及 (19.11)**　[FibreQuotient](FibreQuotient.lean#L313) 的 `fibreEquiv` 把稳定子轨道双射到 D 中 p 上方的素理想。j c 是沿第 j 条投影收缩 c 得到的理想。`divisor_coeff` 对落在同一点的权求和，`divisor_transport` 证明同时变换 c 与权的相容性。`branch_divisor` 和 `unramified_divisor` 识别旧模型的除子。
2. **完备化与穿孔**　[CompletionTensor](CompletionTensor.lean#L118) 把有限代数的基变换识别为沿 pD 的完备化。[CompletionCRT](CompletionCRT.lean) 按素幂分解逐层拼接。[CompletedFibre](CompletedFibre.lean) 的 `completedAlgebra`、`punctured` 和 [PuncturedProduct](PuncturedProduct.lean) 给出完备代数及局部域的乘积分解。`punctured_one` 保证 1 ⊗ f 的每个分量仍是原函数在该点的像。
3. **局部参数与阶**　[DiscInvariants](DiscInvariants.lean#L258) 对固定复常数的非平凡二阶自同构构造奇参数，证明不变环为偶次级数环，并把作用延拓到 Laurent 域。[CompletedOrder](CompletedOrder.lean) 从完备环到幂级数环的同构出发，对分式域构造归一化阶。`order_unchanged` 证明换同构不改变阶，`centre` 从剩余映射检测消失，`integral` 从整闭包得到非负阶元素的整性。
4. **泛点投影与惯性**　[GenericSheets](GenericSheets.lean) 用自同构的线性无关性分开在闭点重合的两条泛点投影。[ProductPlace](ProductPlace.lean) 及 [AffineSource](AffineSource.lean) 的 `factor_label` 由消失判据找回投影穿过的因子。[InertiaLift](InertiaLift.lean) 比较两族嵌入的轨道和，得到实现 u ↦ −u 的群元，中心判据使它固定 c。`inertia_action` 排除恒等元，因为那会使一对移动权在同一个因子上给出相同的泛点投影。由此在每个 a ∈ B 上推出 κ(sa) = σ(κ(a))。
5. **第 384 页的坐标**　[LocalFactors](LocalFactors.lean)、[IntegralOrders](IntegralOrders.lean) 和 [SheetOrders](SheetOrders.lean#L84) 确定嵌入像、正则性和归一化倍率。[SheetSplit](SheetSplit.lean) 以这些投影分裂有限代数。[WeilPoints](WeilPoints.lean) 从通用可逆元取投影，[WeilChart](WeilChart.lean) 证明分裂坐标环为 Laurent 多项式环。[CanonicalSource](CanonicalSource.lean) 构造旧接口所需的 `Source`，并证明生成元、点及阶数相容。非分歧侧用 [Nonbranch](Nonbranch.lean) 和 [NonbranchAffine](NonbranchAffine.lean) 直接在点函子上证明投影双射与取阶公式。
6. **总定理**　[CompletedSource](CompletedSource.lean) 将完备化和局部阶代入两个分支。分歧结论还给出源端到自由除子群的满射。这个满射与目标商群上的 ψₓ 满射有不同的陪域。`CanonicalSource.lean` 中的 `source_induced` 仍须给定 `Transfer` 及 `Induces` 才能进入旧的目标端结论。

## 仍需从原文几何对象给出的数据

- 用 Construction 19.3、Lemma 19.4 的实际 h、x、c 构造仿射模型及商，证明群作用、不变环、权指标、稳定子和表内反射对应。总定理要求 A 是 Noether 整环，p 非零极大，D 为有限无挠 Dedekind 域等。分歧侧还用到 B 为整环以及 c 进分离性。
- 给出底点、上层点和商曲线各点的完备环到复幂级数环的同构，核对底环嵌入、分式域结构、代数性、标量塔和整闭包。尤其要从实际覆盖得到 [CompletedSource](CompletedSource.lean#L20) 的 `hc`、`hd`。奇参数定理允许选取相应底参数，未证明预先独立指定的一对参数满足 t = u²。
- 分歧侧要从实际 Weil 限制给出 `Weil R E` 中的通用元和表示性质。还须补齐换 c 后所有局部域及坐标的相容性，目前已核对除子层的变换。
- Phase 2 和 3 仍须从泛点中心化子构造目标环面坐标和角色，识别几何态射与商群。以上结果未从原文任意 h 推出几何 ψₓ 的满射或 (19.12)。

## 对抗检查与复验

若把一对相反的固定权的坐标同时乘以 t，角色乘积中的变化可能相消。即使要求保单位，把两坐标同乘另一个固定坐标也可能造成同类误读。`representative` 与 `no_shift` 通过 `W.points.symm` 对同一个实际可逆元逐坐标比较，排除在该点有非平凡乘法偏移的坐标。更换表示时必须比较同一实际单位，任意固定的环同态没有这种保证。

独立 AI 数学审查核对了原文、假设、分歧方向、坐标反例和惯性证明。临时副本分别把 `ramified_source` 和 `completed_ramified` 的固定权倍率从 2 改成 1，原版通过，两个错版分别在拉回公式和总定理调用处被拒绝。独立审查的一次批量重放异常退出，改为逐模块后所审模块通过。审查没有替代作者或人类同行评议。已知的 [Goldbach 格论工作](PHASE1-AUDIT-v3.md#与社区工作的关系) 使用轨道或反射数据，本次处理这些局部几何数据如何进入模型，未主张首创。

该历史检查点使用 Lean 与 Mathlib v4.36.0，首次使用可运行 `lake exe cache get`，再运行 `python3 -B verify.py`。本地最终构建、表格与根数据比对、339 条定理的类型和公理检查通过。白名单为 `propext`、`Classical.choice`、`Quot.sound`。32 个模块的 leanchecker 重放分两次完成，28 个沿用首轮哈希和依赖均未变化的结果，4 个新增或修改的模块重新执行。相对公开版新增 21 个模块和 188 条定理。当前复验脚本检查扩展后的主库。
