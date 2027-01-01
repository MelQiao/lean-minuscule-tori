module

public import TargetCharacters

/-! Changing the ground field of an affine group twice. In particular
the character test on the ramified branch uses the same torus over
an algebraic closure of the base field. -/

@[expose] public section
noncomputable section
namespace Liu1912.Target
open Coalgebra Bialgebra
open scoped TensorProduct

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable (F E D A : Type) [Field F] [Field E] [Field D] [Algebra F E] [Algebra F D]
  [Algebra E D] [IsScalarTower F E D] [CommRing A] [Bialgebra F A]

def nest : D ⊗[F] A ≃ₐc[D] D ⊗[E] (E ⊗[F] A) := by
  let e := (Algebra.TensorProduct.cancelBaseChange F E D D A).symm
  refine BialgEquiv.ofAlgEquiv e ?_ ?_
  · apply (AlgHom.liftEquiv F D A D).symm.injective
    apply AlgHom.ext
    intro a
    change counit (R := D) ((1 : D) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a)) =
      counit (R := D) ((1 : D) ⊗ₜ[F] a)
    simp only [TensorProduct.counit_tmul, counit_one, Algebra.smul_def, mul_one]
    rw [← IsScalarTower.algebraMap_apply]
  · apply (AlgHom.liftEquiv F D A _).symm.injective
    apply AlgHom.ext
    intro a
    change Algebra.TensorProduct.map e.toAlgHom e.toAlgHom
      (comul (R := D) ((1 : D) ⊗ₜ[F] a)) =
      comul (R := D) ((1 : D) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a))
    rw [TensorProduct.comul_tmul, TensorProduct.comul_tmul (R := E),
      TensorProduct.comul_tmul, comul_one, comul_one, ← (Coalgebra.Repr.arbitrary F a).eq]
    simp only [TensorProduct.tmul_sum, map_sum, Algebra.TensorProduct.one_def,
      TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
      Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, e,
      Algebra.TensorProduct.cancelBaseChange_symm_tmul]

theorem nest_pure (z : D) (a : A) :
    nest F E D A (z ⊗ₜ[F] a) = z ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a) := rfl

end Liu1912.Target
