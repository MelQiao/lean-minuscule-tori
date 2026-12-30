# Local divisor maps for minuscule tori in Lean 4

This repository studies the local step in Jihao Liu's [*Global Langlands Reciprocity and Functoriality over Function Fields*, liuxiv:2612.0205v2](https://jihaoliu.org/abs/2612.0205v2/), Proposition 19.13, Step 2, pp. 286–288. It is an independent, AI-assisted formalization in Lean 4 and Mathlib.

**Main result.** For the concrete minuscule weight tables of D₄ and E₆, the local divisor map is surjective and its kernel consists exactly of images of weight relations. In the ramified case the development constructs an equivariant section on local torus points before passage to the quotient. The same local argument works for both diagram groups of D₄.

**Scope.** The coordinate calculations are proved directly. A separate theorem transfers the ramified result to affine K-points given split coordinate algebras, character laws and a compatible morphism. The [geometric application](LocalGeometry.md) spells out how the paper supplies these data. The construction of the centralizer, cameral curve and Weil restriction from the original geometric set-up is outside Lean. This repository makes no claim to verify the whole proposition or the global Langlands theorem.

## Where to start

All declarations are in the `Liu1912` namespace. The number in the namespace refers to the relation lattice used in the proof. Lemma 19.12 and equation (19.12) are distinct.

| Result | Lean entry points |
| --- | --- |
| Ramified point section and divisor surjectivity | [Frame.section_product, D4.surjective, E6.surjective](Surjection.lean) |
| Ramified kernel, equation (19.12) | [Branch.kernel](Ramification.lean#L236), [D4.ramified, E6.ramified](Laurent.lean#L167) |
| Split unramified case | [Unramified.kernel, Unramified.d4, Unramified.e6](Unramified.lean) |
| Quadratic fixed field and rational point descent | [Quadratic.fixed_field](FixedField.lean), [Quadratic.Chart.rational](Descent.lean#L167) |
| Ramified affine theorem, including existence and uniqueness of the induced map | [Transfer.Result, D4.local_result, E6.local_result](LocalPoints.lean#L204) |
| Relation lattice and conditional divisor consequences | [Instances.lean](Instances.lean), [Divisors.lean](Divisors.lean) |

Read [LocalGeometry.md](LocalGeometry.md) for the proof and its geometric hypotheses, [Ramification.md](Ramification.md) for the order calculation and [Proof.md](Proof.md) for the supporting lattice argument. [RootData.md](RootData.md) gives the finite root-system checks in Chinese.

## Reproduce

Use elan with the checked-in Lean 4.36.0 toolchain, Git and Python 3.9 or later. The Python checks use only the standard library. Mathlib is pinned by [lake-manifest.json](lake-manifest.json).

```sh
lake exe cache get
python3 -B verify.py
```

The script checks the generated weight tables, compares them with an independent integer enumeration, builds all 11 proof modules with warnings treated as errors, audits 151 theorem types and axiom lists in a separate import and runs `leanchecker` on each module. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. See [verification.txt](verification.txt) for a reference run with the system Python path abbreviated.

## Provenance

The statements and application are due to Jihao Liu. The local proof here uses an integral permutation basis for a single inertia reflection. Liu uses triviality of torus torsors. The local section in this repository does not supply a global section.

Related Lean work by [@carl-joseph-lee](https://github.com/carl-joseph-lee) includes [the reflected local torus](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/52ee17223d4bfd04259deece1d5169b2803fe28e/lean/Conjectures/LanglandsBridges/V219Part2RegularDiscAndReflectedTorus.lean#L180-L205), [the cameral cover](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/52ee17223d4bfd04259deece1d5169b2803fe28e/lean/Conjectures/LanglandsBridges/V219Part4CameralCoverAndMinusculeGenus.lean#L89-L119) and [the minuscule relation lattice](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/52ee17223d4bfd04259deece1d5169b2803fe28e/lean/Conjectures/LanglandsBridges/V219Part12MinusculeRelationLattice.lean#L609-L644) in Goldbach Proofs. In particular, [PR #16086](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/16086) already covers the lattice lemma. The separate lattice derivation here supports the downstream divisor arguments. No priority claim is intended.

AI systems assisted with mathematical reasoning, code generation, testing, review and writing. The repository is independent of the author and the other projects cited here. No endorsement or human peer review is implied.
