# 命题 19.13 第二步 · 从几何对象到局部坐标

[第三版第 371–372 页](https://jihaoliu.org/pdf/2612.0205v3.pdf#page=371) · [第 383–385 页](https://jihaoliu.org/pdf/2612.0205v3.pdf#page=383) · [Lean 主定理](Phase3/PhaseThree.lean#L67) · [详细审计](Phase3/AUDIT-v3.md)

**结论。** 在下列曲线、根数据及泛点中心化子前提下，固定一次泛点态射后，对每个闭点、每个上方点和预先指定的底参数，几何定义的 ψₓ 与坐标模型在每个除子上相等。得到局部点满射、ψₓ 满射和公式 (19.12)。这里的三个阶段是本仓库的分工，均服务于原文 Step 2 的局部部分。

## 把同一个 h 的数据代进去

令 F = ℂ(C)，H = ℂ(C̃ₕ)，E = ℂ(Cₕ)。沿用 Set-up 19.1 的钉扎、根系编号和图自同构作用。下列对应说明如何解释 Lean 前提。**从任意 Hitchin 截面 h 产生这些前提的过程仍在形式化范围之外。**

| 原文数据 | 需要给出的 Lean 输入 | 由此得到 |
| --- | --- | --- |
| Construction 19.3(1–2)，Lemma 19.4(2) | 取 C̃ₕ → C 及正则开集，给出光滑适当模型、正则开集上的有限 étale 覆盖、连通性、相容的群作用与分歧处的反射稳定子。[源端清单](PHASE1-AUDIT-v3.md)列出精确条件。 | [构造商曲线](CurveCoequalizer.lean)并识别纤维。标号 λ 对应的投影是沿 c′ ↦ λc′ 的[函数拉回](CurveCanonical.lean#L35)。 |
| 命题 19.13 证明开头 | 在 F 上取 φ = f₋ + h。用相同的伴随作用和环境群，给出 [Centralizer](Phase2/TargetCentralizer.lean#L51) 代表 φ 的稳定子，记其坐标环为 A。 | 在稳定子中读有理点，以[所有几何角色皆零阶](Phase2/TargetLocal.lean#L54)定义单位子群并取商 Qₓ。 |
| Construction 19.3(3) | [Normalization](Phase2/TargetNormalized.lean#L42) 取同一钉扎的 Cartan 嵌入、泛点的 τ 及把 τ 送到 φ 的内共轭所诱导的唯一分裂。把“余角色只依赖 λc”应用到泛点及其 F 上的换点，即 [ByLabel](Phase2/TargetCurve.lean#L36)。 | 在 H 上读每条余角色，进而[构造并唯一确定](Phase3/ArrowCurve.lean#L87)泛点态射。对 Weil 限制的坐标环 S，拉回方向为 μ ∶ A → S。 |

代码中 `h : T.Checked` 是有限表的证书，`τ : GroupOf η →* Aut V` 是开集上的群作用。论文中的 τ 对应 `J.t`。分别给出类型正确的数据还不能保证钉扎相同。例如在固定读数下把像取逆，核和满射性不变，非分歧生成元的读数却从 λ 变为 −λ。[反向测试](Phase2/TargetDirection.lean)检验固定坐标下的这一差异。

## 怎样检查没有预设 ψₓ

1. [先读任意代表元](Phase3/ArrowGeometric.lean#L75)。将 μ 在点上的映射记为 μₚₜ，对每个几何角色 χ，有 $\chi(\mu_{\mathrm{pt}}(r))=\prod_\lambda r_\lambda^{\langle\chi,\lambda\rangle}$。非分歧点、分歧固定权、交换权的拉回阶分别为 m、2m、(m,m)。交换对只计一个除子系数。
2. [正则单位的像](Phase3/ArrowOrder.lean#L66)落入单位子群。[下降定理](Phase3/ArrowInduced.lean#L45)给出唯一满足 ψₓ(div r) = [μₚₜ(r)] 的同态。这里没有使用坐标模型的核。
3. [再比较两条路径](Phase3/ArrowSquare.lean#L37)，传回满射和核。记 v([λ]) = λ，δ<sub>c</sub>([λ]) = [λc]，则 $\ker\psi_x=\delta_c(\ker v)$。分歧处只要求存在一个权和为零的提升。[第 385 页的修正](Phase3/checks/Correction.lean#L90)给出这样的提升。

## 在 Lean 中从哪里读

在 `Phase3` 项目中导入以下两个模块即可查看结论。

```lean
import ArrowCases
import ArrowClosed

open Liu1912.Cartan.Based.Xmin
#check local_D4
#check local_E6
#check over_closure
```

[实际调用](Phase3/ArrowClosed.lean#L117-L120)先取 Weil 表示 W，再把中心化子 C、分裂 J 和标号相容性 law 代入，得到同一个 μ 和适用于所有闭点的结论。可直接查[非分歧与分歧两组输出](Phase3/ArrowClosed.lean#L75-L111)以及[单点函数测试](Phase3/checks/UseFibre.lean#L58)。[复验命令](Phase3/README.md#复验)也检查这些测试。

**停止位置。** 结论止于局部。未证明一般 h 的输入构造、泛点态射的概形满射及核环面描述、整体有理点满射、整体除子关系 (19.13) 或整个命题。原文引用的整体挠子消失定理未在此核验。

**版本。** 以[第三版](https://jihaoliu.org/abs/2612.0205v3/)为准。[第四版第 384 页](https://jihaoliu.org/pdf/2612.0205v4.pdf#page=384)将命题开头的引用从 Set-up 19.1 改为 Construction 19.7，并明确 gₘᵢₙ 的含义及 Lemma 19.4(3) 的出处。两版 Construction 19.3、Lemma 19.4 和命题 19.13 的证明在去除页眉和空白后提取文本一致。第三版第 384 页的局部计算见[第四版第 385 页](https://jihaoliu.org/pdf/2612.0205v4.pdf#page=385)。
