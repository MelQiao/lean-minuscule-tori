module

public import PhaseTwo
public import TargetPsiLetter

/-! Adversarial checks. Equivariance alone cannot detect inversion.
A non-involutive change of point detects the direction of the action. -/

@[expose] public section
namespace Liu1912.Target.Checks

set_option maxHeartbeats 3000000

def step := D4.table.s 0 ∘ D4.table.s 1 ∘ D4.table.s 2 ∘ D4.table.s 3
def opposite := step ∘ step ∘ step

theorem compatible_inversion :
    (∀ t i, D4.table.label (opposite t) i = - D4.table.label t i) ∧
    (∀ t, opposite t ≠ t) ∧
    (∀ t i, opposite (D4.table.s i t) = D4.table.s i (opposite t)) ∧
    (∀ t, opposite (D4.table.d t) = D4.table.d (opposite t)) ∧
    (∀ t, opposite (D4.swap t) = D4.swap (opposite t)) := by decide +kernel

theorem direction_matters :
    (∀ j, D4.cycle (D4.cycle (D4.cycle j)) = j) ∧
    D4.cycle 0 = 3 ∧ D4.cycle (D4.cycle 0) = 1 ∧
    D4.pairing (D4.cycle 0) 2 = 1 ∧ D4.pairing (D4.cycle (D4.cycle 0)) 2 = 0 := by
  decide +kernel

end Liu1912.Target.Checks

namespace Liu1912.Cartan.Based.Xmin
open Target Quadratic Coalgebra
open scoped TensorProduct
attribute [local instance 80] groupOver
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r k}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked) (spanP : Function.Surjective (value P))
  {F G A V Ω : Type} [Field F] [CommRing G] [HopfAlgebra F G]
  [CommRing A] [HopfAlgebra F A] [IsCocomm F A] [AddCommGroup V] [Module F V]
  (C : Centralizer F G A V) [Algebra F L]
  [Field Ω] [Algebra L Ω] (W : ValuationSubring Ω) (hW : Dominates W)
  (e : AddMonoidAlgebra L (P.rootSpan ℤ) ≃ₐc[L] L ⊗[F] A)

/-- At a fixed chart the inverse point fails the required value at
every label, for any choice of first-order parameter. -/
theorem inverse_rejected (j : Fin n) (z : U) (hz : ord z = 1) :
    ordinaryAt c h spanP C W hW e
      (C.classOf L W (-(axisAt C e (integralLabels c h j).val z))) ≠
      (integralLabels c h j).val := by
  rw [map_neg, map_neg, ordinary_letter c h spanP C W hW e j z hz]
  intro he
  apply (integralLabels c h j).property.1
  apply LinearMap.ext
  intro a
  exact neg_eq_self.mp (DFunLike.congr_fun he a)

end Liu1912.Cartan.Based.Xmin
