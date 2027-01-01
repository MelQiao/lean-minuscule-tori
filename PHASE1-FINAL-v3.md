# 从覆盖曲线到局部 Weil 限制的标准投影

[刘济豪第三版原文，第 384 页](https://jihaoliu.org/pdf/2612.0205v3.pdf#page=384) · [整格极小权入口](PhaseOneWeights.lean#L39) · [几何结论](PhaseOne.lean#L38) · [输入与复验](PHASE1-AUDIT-v3.md)

**核对范围是 Proposition 19.13 第 2 步的源端。** 在 Construction 19.3(1) 的正则开覆盖及其光滑完备模型上，采用 Lemma 19.4(2) 的连通性和稳定子结论。对任意闭点 x、任意上方点 c 和任意预先指定的底参数 t，Lean 给出商曲线 Cₕ、各标号映射 ℓλ(c′) = λc′、相应的局部域和 Weil 限制的逐权投影。此处没有预设相容的完备坐标或逐权阶数。

原文选取函数 r，使其在 λc 处为一阶参数，在其余点为 1。下表给出更一般的计算。记 m 为任意非零局部函数在 Cₕ 上该点的归一化阶，可以是负数、零或正数。原文在 λc 处取 m = 1。两个指数依次属于 Cₕ → C 和 C̃ₕ → Cₕ。

| x 及权 λ 的情形 | Cₕ 上的局部域 | 两段指数 | 拉到 c 后的阶 | Lean |
|---|---|---|---|---|
| 非分歧 | K = ℂ((t)) | 1，1 | m | [ordinary_row](PhaseOne.lean#L109) |
| 分歧，sλ = λ | K = ℂ((u²)) | 1，2 | 2m | [fixed_row](PhaseOne.lean#L119) |
| 分歧，sλ ≠ λ | 一个 L = ℂ((u)) | 2，1 | m、m | [exchanged_row](PhaseOne.lean#L135) |

最后一行中 λc 和 (sλ)c 是同一个点。两个拉回分别为 F(u) 和 F(−u)，只计一个除子系数。取 F(u) = u + u² 即可看出，它们通常不互为相反数。非分歧情形的代码以类型 `L` 表示底 Laurent 域，表中第一行没有二次换基。

## 为什么读到的是原文的投影

1. 在底曲线的仿射开集上取带标号覆盖的对角不变环，粘合并证明[概形商的泛性质](CurveCoequalizer.lean)。[整格标号与编号标号的同构](CurveIntegralQuotient.lean#L32)保持每一条 ℓλ。由此得到闭纤维支撑与稳定子轨道的对应，以及 (19.11) 的[等变性](CurveIntegralQuotient.lean#L92)。
2. 闭点剩余次数为 1，故覆盖的分歧指数是[稳定子的阶](CurveIndex.lean#L37)。在分歧点，先给定 t，再将其拉回写成上方参数的平方乘一个单位，吸收单位的平方根，得到 f⁎t = u²。非平凡惯性在完备环上忠实，因而将 u 送到 −u。[同一底参数同时适用于所有上方点](CurveAllParameters.lean#L38)，[两种根都给出完整比较](CurveAnySign.lean#L60)。
3. 令 F = ℂ(C)，E = ℂ(Cₕ)。对 `K ⊗_F E` 的同一个元素，第 λ 个投影在纯张量 a ⊗ w 上等于 a 乘以 ℓλ⁎w 在 c 的展开。这个 [Generic 等式](CurveCanonical.lean#L35)由[实际仿射图与全局函数域](CurveWeilAt.lean)证明。在局部亚纯函数上，[同一投影](CurveRead.lean#L54)先取 λc 分量，再按上表代入。固定权用 t ↦ u²，交换权直接读上方变量。因而一般的阶数公式也适用于原文[指定的一阶参数](CurveWeilParameter.lean#L28)。
4. 若 gc = c′，应同时将 λ 换成 gλ。对分歧点的两组参数 (t,u)、(t′,u′) 和给定的 g，有唯一底环单位 b 满足 g⁎u′ = u f⁎b 及 t′ = t b²。固定 t 时只剩两种符号。所有标号一起按[同一个坐标变换](CurveWeilMove.lean#L34)搬移，阶数和几何除子不变。b 的唯一性依赖于所选 g。

**复验。** [主库完整日志](verification-phase1-v3.txt)记录了 405 个模块的编译、公理审计及逐一内核重放，全部通过。主入口实际依赖其中 213 个模块。[独立测试](checks/Review.lean)分别在 (D₄,C₃)、(D₄,S₃) 和 (E₆,C₂) 的编号与钉扎条件下调用了源端结论。

**范围。** 以上结论只涉及源端。[Phase 2](Phase2/README.md) 处理泛点中心化子 Tₕ、全部几何角色及商群 Qₓ。[Phase 3](Phase3/README.md) 识别实际态射，并推出几何 ψₓ 的满射性和核公式 (19.12)。本说明没有重证整个 Lemma 19.4、Proposition 19.13 或其引用链。
