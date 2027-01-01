# 从泛点环面态射到局部除子映射 ψₓ

[刘济豪，liuxiv:2612.0205v3](https://jihaoliu.org/abs/2612.0205v3/) · 命题 19.13，Step 2 的局部部分，第 383–385 页

[主定理](PhaseThree.lean#L67) · [直接读局部结论](ArrowClosed.lean#L49) · [逐项依赖及审查](AUDIT-v3.md) · [复验日志](verification-arrow-v3.txt)

**在原文的覆盖、根数据和泛点中心化子前提下，Lean 已证明几何定义的 ψₓ 与两种局部坐标模型逐个除子一致。** Weil 限制在局部域上的点满射到 Tₕ,ₓ。由此得到 ψₓ 的满射，以及对任意上方点 c 成立的 (19.12)。

$$
\ker\psi_x=\delta_c(\mathrm{Rel}),\qquad
\delta_c(m)=m_c=\sum_{\lambda\in X_{\min}}m_\lambda[\lambda_c],
\qquad
\mathrm{Rel}=\ker\bigl(v:\mathbf Z[X_{\min}]\to X\bigr),\quad v([\lambda])=\lambda.
$$

这里的除子取在纤维支撑上。分歧处，一个二元轨道只有一个除子生成元。**判定一个除子属于核，只需它有一个权和为零的提升。** 同一除子的其他提升可以有非零权和。

## 这次补上的证明

1. **同一个泛点态射用于所有闭点。** [from_curve](ArrowCurve.lean#L87) 从几何标号及泛点分裂构造态射。[群律和每条基余角色的像](ArrowLaw.lean#L25) 唯一确定它，基余角色按 [λ] ↦ λ 映到目标。对固定的 Weil 表示，坐标环上的拉回记作 μ。[上阶段](../Phase2/TargetPsiLetter.lean#L147) 非分歧计算所用的 μ 和基轴条件现在都有了证明。
2. **先在取商前比较。** 给定任意局部代表元 r，记其像为 a = μₚₜ(r)，沿 c′ ↦ λc′ 的函数拉回为 rλ。[reads_all](ArrowGeometric.lean#L75) 对每个几何角色 χ 证明下式。同一 χ 的指数对所有 r 通用，允许单位和负阶。

$$
\chi(\mu_{\mathrm{pt}}(r))=\prod_{\lambda\in X_{\min}} r_\lambda^{\langle\chi,\lambda\rangle}.
$$

3. **从取阶得到 ψₓ。** [正规单位的像](ArrowOrder.lean#L66) 落入全部几何角色皆零阶的子群。每个除子都有代表元，[unique_descent](ArrowInduced.lean#L45) 由此构造唯一满足 ψₓ(div r) = [μₚₜ(r)] 的同态。这里 μₚₜ 表示 μ 在点上给出的映射。最后才[比较两条路径](ArrowSquare.lean#L37)，得到对所有除子 d 成立的等式

$$
\iota_Q\bigl(\psi_x(d)\bigr)
=\psi_x^{\mathrm{model}}\bigl(\iota_D(d)\bigr).
$$

| 第 384 页的情形 | 单点参数拉到 c 后的阶 | 商类或角色读数 |
|---|---|---|
| [非分歧](ArrowOrdinaryAt.lean#L53) | 对应分量为 1 | 在 Qₓ ≃ X 下，ψₓ(λc) = λ |
| [反射固定 λ](ArrowBranchAt.lean#L56) | 一个分量为 2 | χ(a) 的阶为 ⟨χ, 2λ⟩ |
| [反射交换 λ 和 sαλ](ArrowBranchAt.lean#L56) | 两个分量各为 1 | χ(a) 的阶为 ⟨χ, λ + sαλ⟩ |

[单点函数测试](checks/UseFibre.lean#L58) 还验证了所选轨道之外的所有分量都等于 1。分歧时 t = u²，以 u 计阶。对 λ₀ = v(m)，零像判据是 λ₀ + sαλ₀ = 0。[第 385 页的逐步修正](checks/Correction.lean#L90) 从原根数据中选取根 β 和极小余权 λ′，满足 ⟨β, α∨⟩ = −1、⟨α, λ′⟩ = 1，令 z = −⟨β, λ₀⟩。将 m 减去 z 倍的 [λ′] − [sαλ′] 后，除子不变。若原除子在核里，修正后的权和为零。对固定的这对权，z 唯一。

[换参数和换上方点](ArrowChoices.lean#L47) 时，实际点的域代换诱导商同构，且 $\delta_{gc}(gm)=\delta_c(m)$。固定底坐标和赋值环，仅把 u 换成 −u 时，[两份 ψₓ 严格相等](ArrowSigns.lean#L45)。

## 如何使用及引用

- [phase_three](PhaseThree.lean#L67) 的结论是 [LocalStep](PhaseThree.lean#L40)。[local_D4 和 local_E6](ArrowCases.lean#L37) 用给定的钉扎作用与 Cartan 编号覆盖 (D₄,C₃)、(D₄,S₃)、(E₆,C₂)。[over_closure](ArrowClosed.lean#L49) 直接取出共同代数闭包、支配赋值环、几何 ψₓ、满射和核。
- 前提沿用[曲线与根数据](../PHASE1-AUDIT-v3.md)及[泛点中心化子、归一化分裂和余角色标号相容性](../Phase2/README.md)。应用到论文时，这些数据须来自同一个 Hitchin 截面 h 和同一钉扎。Lean 未从任意 h 构造并验证这些输入。代码中的 `h : T.Checked` 仅是有限表的证明。
- 此处止于局部识别。泛点态射的概形满射与核环面的描述、整体有理点满射、(19.13)、Higgs 丛分类及命题 19.13 的整体结论均不在本证明内。独立审查由不同上下文的 AI 子代理完成，尚无作者或外部同行的验收结论。

```lean
import ArrowCases
import ArrowClosed

open Liu1912.Cartan.Based.Xmin
#check phase_three
#check local_D4
#check local_E6
#check over_closure
```

## 复验

在仓库根目录中使用 elan 管理的 Lean 4.36.0 和 Python 3.9 以上。父项目的 `lake-manifest.json` 已锁定外部依赖。

```sh
set -e
shasum -a 256 -c checks/phase1.sha256
(cd Phase2 && shasum -a 256 -c target.sha256)
lake exe cache get
cd Phase3
mkdir -p .lake
test -e .lake/packages || ln -s ../../.lake/packages .lake/packages
shasum -a 256 -c arrow.sha256
shasum -a 256 -c checks/examples.sha256
python3 -B -u verify_arrow.py
lake env python3 -B -u checks/verify_examples.py
```

[主库](arrow.sha256) 37 个模块及[附加测试](checks/examples.sha256) 3 个模块共 105 条定理，均在两个独立目录中通过严格编译、公理检查和内核重放。构建、逐项类型、公理、内核重放以及独立复验结果见[验收记录](AUDIT-v3.md)。
