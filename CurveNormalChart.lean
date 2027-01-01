module

public import CurveNormalSections
public import CurveSchemeAction

/-! On every nonempty affine of the base, the ring in the relative
normalization is the integral closure in the finite extension of
function fields. It is finite and Dedekind. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] (hdim : topologicalKrullDim X ≤ 1)
    (q : Y ⟶ X) (hq : q (genericPoint Y) = genericPoint X)
    (fin : (pointPull q hq).Finite)
    (hn : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))

include hq in
theorem nonempty_over_generic (S : X.Opens) [Nonempty S] :
    Nonempty (q ⁻¹ᵁ S) := by
  obtain ⟨x⟩ := ‹Nonempty S›
  have h : genericPoint X ∈ S :=
    (genericPoint_spec X).specializes (Set.mem_univ x.val) |>.mem_open S.isOpen x.property
  exact ⟨⟨genericPoint Y, show q _ ∈ S from hq.symm ▸ h⟩⟩

include π hdim fin hn in
set_option maxHeartbeats 1200000 in
theorem normalization_chart {S : X.Opens} [Nonempty S] (hS : IsAffineOpen S) :
    letI := (q.app S).hom.toAlgebra
    Module.Finite Γ(X, S) (integralClosure Γ(X, S) Γ(Y, q ⁻¹ᵁ S)) ∧
    IsDedekindDomain (integralClosure Γ(X, S) Γ(Y, q ⁻¹ᵁ S)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := dedekind_sections hS hdim (smooth_normal π hdim)
  have := nonempty_over_generic q hq S
  have := functionField_isFractionRing_of_isAffineOpen X S hS
  let _ := (q.app S).hom.toAlgebra
  let _ : Algebra X.functionField Y.functionField := (pointPull q hq).toAlgebra
  have : Module.Finite X.functionField Y.functionField := fin
  have : CharZero X.functionField := charZero_of_injective_ringHom
    (((algebraMap Γ(X, S) X.functionField).comp (constants π S)).injective)
  let _ := ((Y.germToFunctionField _).hom.comp (q.app S).hom).toAlgebra
  have : IsScalarTower Γ(X, S) Γ(Y, q ⁻¹ᵁ S) Y.functionField := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(X, S) X.functionField Y.functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    have e := pointPull_germ q hq (U := S) (V := q ⁻¹ᵁ S) le_rfl
      (((genericPoint_spec X).mem_open_set_iff S.isOpen).mpr (by simpa using ‹Nonempty S›))
      (((genericPoint_spec Y).mem_open_set_iff (q ⁻¹ᵁ S).isOpen).mpr
        (by simpa using ‹Nonempty (q ⁻¹ᵁ S)›)) a
    rw [Scheme.Hom.appLE_eq_app] at e
    exact e.symm
  let D := integralClosure Γ(X, S) Γ(Y, q ⁻¹ᵁ S)
  let _ := ((Y.germToFunctionField _).hom.comp D.val.toRingHom).toAlgebra
  have ht : IsScalarTower Γ(X, S) D Y.functionField := IsScalarTower.of_algebraMap_eq' rfl
  have : IsIntegralClosure D Γ(X, S) Y.functionField :=
    closure_in_field Γ(X, S) Γ(Y, q ⁻¹ᵁ S) Y.functionField
      (Y.germToFunctionField_injective _) (integral_on_open _ hn)
  exact ⟨@IsIntegralClosure.finite Γ(X, S) X.functionField _ _ _ _ Y.functionField _ D
      _ _ _ _ _ _ _ ht _ _ _ _ _,
    @IsIntegralClosure.isDedekindDomain Γ(X, S) X.functionField _ _ _ _ Y.functionField _ D
      _ _ _ _ _ _ _ ht _ _ _ _ _⟩

end Liu1912.CurveScheme
