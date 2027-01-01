module

public import CurveTensor
public import CurveSchemeAction
public import Mathlib.RingTheory.Localization.Integral

/-! On a finite cover, the affine and function-field descriptions of the generic
fibre agree through the pullback on the generic stalks. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveTensor
open AlgebraicGeometry CategoryTheory CurveScheme
open scoped TensorProduct

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (f : Y ⟶ X) [AlgebraicGeometry.Surjective f] {U : X.Opens} [Nonempty U]

def basePull (f : Y ⟶ X) [AlgebraicGeometry.Surjective f] (U : X.Opens) [Nonempty U] :
    Γ(X, U) →+* Y.functionField :=
  (genericPull f).comp (algebraMap Γ(X, U) X.functionField)

theorem field_tower (U : X.Opens) [Nonempty U] :
    letI := (genericPull f).toAlgebra
    letI := (basePull f U).toAlgebra
    IsScalarTower Γ(X, U) X.functionField Y.functionField := by
  let _ := (genericPull f).toAlgebra
  let _ := (basePull f U).toAlgebra
  exact IsScalarTower.of_algebraMap_eq' rfl

theorem section_tower (U : X.Opens) [Nonempty U] :
    letI := nonempty_preimage f U
    letI := (f.app U).hom.toAlgebra
    letI := (basePull f U).toAlgebra
    IsScalarTower Γ(X, U) Γ(Y, f ⁻¹ᵁ U) Y.functionField := by
  have := nonempty_preimage f U
  let _ := (f.app U).hom.toAlgebra
  let _ := (basePull f U).toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro a
  have e := genericPull_apply f (U := U) (V := f ⁻¹ᵁ U) le_rfl a
  rw [Scheme.Hom.appLE_eq_app] at e
  exact e

variable [AlgebraicGeometry.IsFinite f] (hU : IsAffineOpen U)

include hU in
theorem algebraic_generic :
    letI := (basePull f U).toAlgebra
    Algebra.IsAlgebraic Γ(X, U) Y.functionField := by
  have := nonempty_preimage f U
  let _ := (genericPull f).toAlgebra
  let _ := (f.app U).hom.toAlgebra
  let _ := (basePull f U).toAlgebra
  have := field_tower f U
  have := section_tower f U
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have := functionField_isFractionRing_of_isAffineOpen Y _ (hU.preimage f)
  have := finite_sections f hU
  exact IsFractionRing.comap_isAlgebraic_iff.mpr
    (isAlgebraic_of_isFractionRing Γ(X, U) Γ(Y, f ⁻¹ᵁ U) X.functionField Y.functionField)

variable (K : Type) [CommRing K] [Algebra Γ(X, U) K] [Algebra X.functionField K]
  [IsScalarTower Γ(X, U) X.functionField K]

def sectionsEquiv :
    letI := (genericPull f).toAlgebra
    letI := (f.app U).hom.toAlgebra
    K ⊗[Γ(X, U)] Γ(Y, f ⁻¹ᵁ U) ≃ₐ[K] K ⊗[X.functionField] Y.functionField := by
  have := nonempty_preimage f U
  let _ := (genericPull f).toAlgebra
  let _ := (f.app U).hom.toAlgebra
  let _ := (basePull f U).toAlgebra
  have := field_tower f U
  have := section_tower f U
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have := functionField_isFractionRing_of_isAffineOpen Y _ (hU.preimage f)
  have := finite_sections f hU
  exact fractionEquiv Γ(X, U) Γ(Y, f ⁻¹ᵁ U) X.functionField Y.functionField K

theorem sectionsEquiv_tmul (k : K) (d : Γ(Y, f ⁻¹ᵁ U)) :
    letI := nonempty_preimage f U
    letI := (genericPull f).toAlgebra
    letI := (f.app U).hom.toAlgebra
    sectionsEquiv f hU K (k ⊗ₜ[Γ(X, U)] d) =
      k ⊗ₜ[X.functionField] algebraMap Γ(Y, f ⁻¹ᵁ U) Y.functionField d := by
  have := nonempty_preimage f U
  let _ := (genericPull f).toAlgebra
  let _ := (f.app U).hom.toAlgebra
  let _ := (basePull f U).toAlgebra
  have := field_tower f U
  have := section_tower f U
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have := functionField_isFractionRing_of_isAffineOpen Y _ (hU.preimage f)
  have := finite_sections f hU
  exact fractionEquiv_tmul Γ(X, U) Γ(Y, f ⁻¹ᵁ U) X.functionField Y.functionField K k d

theorem sectionsEquiv_one_tmul (d : Γ(Y, f ⁻¹ᵁ U)) :
    letI := nonempty_preimage f U
    letI := (genericPull f).toAlgebra
    letI := (f.app U).hom.toAlgebra
    sectionsEquiv f hU K (1 ⊗ₜ[Γ(X, U)] d) =
      (1 : K) ⊗ₜ[X.functionField] algebraMap Γ(Y, f ⁻¹ᵁ U) Y.functionField d :=
  sectionsEquiv_tmul f hU K 1 d

end Liu1912.CurveTensor
