# Local divisor maps for minuscule tori in Lean 4

[中文导读与原文对照](V3-INPUTS.md) · [局部证明](Phase3/README.md) · [假设与审计](Phase3/AUDIT-v3.md) · [Reproduce](#reproduce)

This repository formalizes the **local part of Proposition 19.13, Step 2** in Jihao Liu's [*Global Langlands reciprocity and functoriality over function fields*, liuxiv:2612.0205v3, pp. 383–385](https://jihaoliu.org/pdf/2612.0205v3.pdf#page=383). The three stages connect the geometric objects to the coordinate calculation for D₄ with C₃ or S₃ and E₆ with C₂.

**Result under the geometric hypotheses below.** A single morphism over the function field induces the local maps on divisors. For every closed point $x$ and every point $c$ of the cameral curve over it, the map on local points is surjective, and

$$
\psi_x:\operatorname{Div}_x(C_h)\twoheadrightarrow Q_x,\qquad
\ker\psi_x=\delta_c(\operatorname{Rel}),\qquad
\delta_c(m)=\sum_{\lambda\in X_{\min}}m_\lambda[\lambda_c].
$$

Here $\operatorname{Rel}$ is the kernel of the integral map $[\lambda]\mapsto\lambda$. At a branch point two exchanged weights give **one** divisor generator. Membership in the kernel means that **some** lift has weight sum zero. [The correction argument](Phase3/checks/Correction.lean#L90) produces such a lift.

## What the three stages prove

| Stage | Geometric comparison | Entry point and verification |
| --- | --- | --- |
| 1 · Source | Construct the labelled quotient and identify projections of the Weil restriction with actual pullbacks. For a given base parameter $t$, obtain $t=u^2$ at a simple branch point. The three order patterns are $m$, $2m$ and $(m,m)$. | [phase_one](PhaseOneWeights.lean#L39) · [inputs](PHASE1-AUDIT-v3.md) · [log](verification-phase1-v3.txt) |
| 2 · Target | Identify the geometric characters of the given generic centralizer, the order-zero subgroup and $Q_x$ on the same local fields as the source. | [phase_two](Phase2/PhaseTwo.lean#L59) · [inputs](Phase2/README.md) · [log](Phase2/verification-target-v3.txt) |
| 3 · Map | Construct the generic morphism by descent. Prove the character formula on representatives, descend through regular units, and compare the induced geometric map with the coordinate model on every divisor. Recover surjectivity and (19.12). | [phase_three](Phase3/PhaseThree.lean#L67) · [local output](Phase3/ArrowClosed.lean#L49) · [log](Phase3/verification-arrow-v3.txt) |

**Scope.** The inputs include the regular cover and its model, the inertia and root data, a [represented centralizer](Phase2/TargetCentralizer.lean#L51), a [normalized generic splitting](Phase2/TargetNormalized.lean#L42) and [compatibility of cocharacters with the geometric labels](Phase2/TargetCurve.lean#L36). They must come from the same Hitchin section and pinning. The theorem quantifies over these data. Constructing the inputs from arbitrary $h$ is outside its scope. The local map, its representative formula, its surjectivity and its kernel are conclusions. The global rational-point lift, a scheme-theoretic description of the generic kernel, (19.13) and the rest of the proposition remain outside this result.

For the local surjection we use an integral permutation basis for an inertia reflection. This produces a local equivariant section. It supplies no global section. The [earlier coordinate calculation](https://github.com/MelQiao/lean-minuscule-tori/tree/452d1d3728888726eaab0a2bf0873215e6798e1c) and its [geometric notes](LocalGeometry.md) describe the previous starting point.

## Reproduce

Use Git, elan, Lean 4.36.0 and Python 3.9 or later. Mathlib is pinned in [lake-manifest.json](lake-manifest.json). From the repository root, run the following in a POSIX shell to check the three manifests and the examples, build the final theorem with its dependencies and verify Phase 3.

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

[Phase 1](PHASE1-AUDIT-v3.md#复验方法) and [Phase 2](Phase2/README.md#复验) have separate full checks, including their own examples. The three libraries contain 405, 26 and 37 modules respectively. Building the final stage only imports the earlier modules it uses. Each full verifier checks declaration types and axioms, audits generated constants and replays the library modules individually with `leanchecker`. Allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Axiom checks leave explicit mathematical hypotheses in the theorem statements.

## Sources and related work

The original statements and application are due to Jihao Liu. [Version 4](https://jihaoliu.org/pdf/2612.0205v4.pdf#page=385) moves the central local calculation to p. 385. We use [version 3](https://jihaoliu.org/abs/2612.0205v3/) throughout. See the [source comparison](V3-INPUTS.md) for the change in the opening reference.

Goldbach Proofs covers [the lattice lemma, PR #16086](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/16086) and [the abstract reflection correction, PR #16483](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/16483). [The comparison with related work](Phase3/AUDIT-v3.md#4-与相邻工作的分界) separates those calculations from the geometric identification here. No priority claim is intended. Files adapted from Mathlib retain their notices and [license](LICENSE-Mathlib).

ChatGPT and Codex assisted with mathematical reasoning, Lean code, testing, review and writing. This is independent work. Review by AI agents implies neither author endorsement nor human peer review.
