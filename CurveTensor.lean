module

public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.TensorProduct.Maps

/-! Base change from an affine curve algebra to its generic fibre.
We only need algebraicity of the upper ring over the base. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveTensor
open scoped TensorProduct

variable (A D F E : Type*) [CommRing A] [CommRing D] [Field F] [Field E]
  [Algebra A D] [Algebra A F] [Algebra A E] [Algebra D E] [Algebra F E]
  [IsScalarTower A D E] [IsScalarTower A F E]
  [IsFractionRing A F] [IsFractionRing D E] [Algebra.IsAlgebraic A D]

theorem fraction_pushout : Algebra.IsPushout A F D E := by
  have : IsDomain D := (IsFractionRing.injective D E).isDomain
  have : FaithfulSMul A D := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    have inj : Function.Injective (algebraMap A E) := by
      rw [IsScalarTower.algebraMap_eq A F E]
      exact (algebraMap F E).injective.comp (IsFractionRing.injective A F)
    rw [IsScalarTower.algebraMap_eq A D E] at inj
    exact Function.Injective.of_comp inj
  infer_instance

variable (K : Type*) [CommRing K] [Algebra A K] [Algebra F K] [IsScalarTower A F K]

/-- First localize the finite algebra at the generic point, then extend scalars to K. -/
def fractionEquiv : K ⊗[A] D ≃ₐ[K] K ⊗[F] E := by
  have := fraction_pushout A D F E
  exact (Algebra.TensorProduct.cancelBaseChange A F K K D).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := K) (A₁ := K))
      (Algebra.IsPushout.equiv A F D E))

theorem fractionEquiv_tmul (k : K) (d : D) :
    fractionEquiv A D F E K (k ⊗ₜ[A] d) = k ⊗ₜ[F] algebraMap D E d := by
  have := fraction_pushout A D F E
  simp [fractionEquiv, Algebra.IsPushout.equiv_tmul]

theorem fractionEquiv_one_tmul (d : D) :
    fractionEquiv A D F E K (1 ⊗ₜ[A] d) = (1 : K) ⊗ₜ[F] algebraMap D E d :=
  fractionEquiv_tmul A D F E K 1 d

theorem fractionEquiv_symm_tmul (k : K) (d : D) :
    (fractionEquiv A D F E K).symm (k ⊗ₜ[F] algebraMap D E d) = k ⊗ₜ[A] d :=
  (fractionEquiv A D F E K).symm_apply_eq.mpr (fractionEquiv_tmul A D F E K k d).symm

end Liu1912.CurveTensor
