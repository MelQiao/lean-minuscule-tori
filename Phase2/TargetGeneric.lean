module

public import TargetBaseChange
public import TargetDeck

/-! Specialize a single isomorphism at the generic point of the
cameral curve. Both cocharacters and characters are computed by
ordinary scalar extension of functions at a chosen embedding. -/

@[expose] public section
noncomputable section
namespace Liu1912.Target
open Coalgebra Bialgebra Quadratic
open scoped TensorProduct
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring

variable {F E D A M : Type} [Field F] [Field E] [Field D] [Algebra F E] [Algebra F D]
  [CommRing A] [Bialgebra F A] [AddCommGroup M]
  (v : E →ₐ[F] D) (e : AddMonoidAlgebra E M ≃ₐc[E] E ⊗[F] A)

theorem viaTower :
    letI := v.toRingHom.toAlgebra
    IsScalarTower F E D := by
  let := v.toRingHom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun z => (v.commutes z).symm

def specialize : AddMonoidAlgebra D M ≃ₐc[D] D ⊗[F] A :=
  letI := v.toRingHom.toAlgebra
  letI := viaTower v
  (extendSplit D e).trans (nest F E D A).symm

theorem specialize_mon (x : M) :
    specialize v e (.single x 1) =
      Algebra.TensorProduct.map v (AlgHom.id F A) (e (.single x 1)) := by
  let := v.toRingHom.toAlgebra
  let := viaTower v
  change (nest F E D A).symm (extendSplitAlg D e (.single x 1)) = _
  rw [extendSplitAlg_single]
  generalize e (.single x 1) = z
  change Algebra.TensorProduct.cancelBaseChange F E D D A (1 ⊗ₜ[E] z) = _
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [TensorProduct.tmul_add, map_add, ha, hb, map_add]
  | tmul a b =>
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one,
      Algebra.TensorProduct.map_tmul]
    rfl

theorem specialize_pull (a : A) :
    (specialize v e).symm (1 ⊗ₜ[F] a) =
      AddMonoidAlgebra.mapRingHom M v.toRingHom (e.symm (1 ⊗ₜ[F] a)) := by
  let := v.toRingHom.toAlgebra
  let := viaTower v
  change (extendSplitAlg D e).symm (nest F E D A (1 ⊗ₜ[F] a)) = _
  rw [nest_pure]
  change AddMonoidAlgebra.scalarTensorEquiv E D
    ((1 : D) ⊗ₜ[E] (e.symm ((1 : E) ⊗ₜ[F] a))) = _
  rw [AddMonoidAlgebra.scalarTensorEquiv_tmul, one_smul]
  rfl

def atLabel (f : M →+ ℤ) (a : A) : AddMonoidAlgebra E ℤ :=
  AddMonoidAlgebra.mapDomainBialgHom E f (e.symm (1 ⊗ₜ[F] a))

theorem change_coefficients (f : M →+ ℤ) (z : AddMonoidAlgebra E M) :
    AddMonoidAlgebra.mapDomainBialgHom D f (AddMonoidAlgebra.mapRingHom M v.toRingHom z) =
      AddMonoidAlgebra.mapRingHom ℤ v.toRingHom (AddMonoidAlgebra.mapDomainBialgHom E f z) := by
  have he : (AddMonoidAlgebra.mapDomainBialgHom D f).toAlgHom.toRingHom.comp
        (AddMonoidAlgebra.mapRingHom M v.toRingHom) =
      (AddMonoidAlgebra.mapRingHom ℤ v.toRingHom).comp
        (AddMonoidAlgebra.mapDomainBialgHom E f).toAlgHom.toRingHom := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro r
      change AddMonoidAlgebra.mapDomainBialgHom D f
        (AddMonoidAlgebra.mapRingHom M v.toRingHom (.single 0 r)) =
        AddMonoidAlgebra.mapRingHom ℤ v.toRingHom
          (AddMonoidAlgebra.mapDomainBialgHom E f (.single 0 r))
      rw [AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.mapDomainBialgHom_single,
        AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidAlgebra.mapRingHom_single]
    · intro m
      change AddMonoidAlgebra.mapDomainBialgHom D f
        (AddMonoidAlgebra.mapRingHom M v.toRingHom (.single m 1)) =
        AddMonoidAlgebra.mapRingHom ℤ v.toRingHom
          (AddMonoidAlgebra.mapDomainBialgHom E f (.single m 1))
      rw [AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.mapDomainBialgHom_single,
        AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidAlgebra.mapRingHom_single]
  exact DFunLike.congr_fun he z

section
variable [Algebra F L]

theorem axis_specialize (u : E →ₐ[F] L) (f : M →+ ℤ) (a : A) :
    axis (specialize u e) f (1 ⊗ₜ[F] a) =
      AddMonoidAlgebra.mapRingHom ℤ u.toRingHom (atLabel e f a) := by
  change AddMonoidAlgebra.mapDomainBialgHom L f ((specialize u e).symm (1 ⊗ₜ[F] a)) = _
  rw [specialize_pull]
  exact change_coefficients u f _

theorem axis_compare (u w : E →ₐ[F] L) (f g : M →+ ℤ)
    (h : ∀ a, AddMonoidAlgebra.mapRingHom ℤ w.toRingHom (atLabel e g a) =
      AddMonoidAlgebra.mapRingHom ℤ u.toRingHom (atLabel e f a)) :
    axis (specialize w e) g = axis (specialize u e) f := by
  have eq : (axis (specialize w e) g).toAlgHom = (axis (specialize u e) f).toAlgHom := by
    apply (AlgHom.liftEquiv F L A _).symm.injective
    apply AlgHom.ext
    intro a
    exact (axis_specialize e w g a).trans ((h a).trans (axis_specialize e u f a).symm)
  exact DFunLike.ext _ _ fun z => DFunLike.congr_fun eq z

end
end Liu1912.Target
