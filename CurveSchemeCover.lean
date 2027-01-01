module

public import CurveScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.Basic.Complex.Basic

/-! Sections of a finite cover and the complex structure on a base chart. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory

variable {X Y : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) (U : X.Opens)

/-- The pullback of constants along the structure map, restricted to U. -/
def constants : ℂ →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ π.appLE ⊤ U (by simp)).hom

variable {U}

theorem finiteType_sections [LocallyOfFiniteType π] (hU : IsAffineOpen U) :
    letI := (constants π U).toAlgebra
    Algebra.FiniteType ℂ Γ(X, U) := by
  have h := π.finiteType_appLE (isAffineOpen_top _) hU (by simp)
  exact h.comp (RingHom.FiniteType.of_surjective _
    (Scheme.ΓSpecIso (.of ℂ)).symm.commRingCatIsoToRingEquiv.surjective)

variable (f : Y ⟶ X)

theorem constant_pullback (U : X.Opens) :
    constants (f ≫ π) (f ⁻¹ᵁ U) = (f.app U).hom.comp (constants π U) := by
  unfold constants
  rw [← CommRingCat.hom_comp, Category.assoc,
    f.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]

theorem scalar_tower (U : X.Opens) :
    letI := (constants π U).toAlgebra
    letI := (constants (f ≫ π) (f ⁻¹ᵁ U)).toAlgebra
    letI := (f.app U).hom.toAlgebra
    IsScalarTower ℂ Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := by
  let := (constants π U).toAlgebra
  let := (constants (f ≫ π) (f ⁻¹ᵁ U)).toAlgebra
  let := (f.app U).hom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq' (constant_pullback π f U)

variable [AlgebraicGeometry.IsFinite f]

theorem finite_sections (hU : IsAffineOpen U) :
    letI := (f.app U).hom.toAlgebra
    Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) :=
  f.finite_app U hU

variable [AlgebraicGeometry.Surjective f]

omit [AlgebraicGeometry.IsFinite f] in
theorem nonempty_preimage (U : X.Opens) [Nonempty U] : Nonempty (f ⁻¹ᵁ U) := by
  obtain ⟨x⟩ := ‹Nonempty U›
  obtain ⟨y, hy⟩ := f.surjective x.1
  exact ⟨⟨y, show f y ∈ U by rw [hy]; exact x.2⟩⟩

variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]

theorem torsionFree_sections (U : X.Opens) [Nonempty U] :
    letI := (f.app U).hom.toAlgebra
    Module.IsTorsionFree Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := by
  have := nonempty_preimage f U
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  let := (f.app U).hom.toAlgebra
  exact Module.isTorsionFree_iff_algebraMap_injective.mpr (f.app_injective U)

theorem dedekind_above [IsLocallyNoetherian X] (hU : IsAffineOpen U) [Nonempty U]
    (hdim : topologicalKrullDim X ≤ 1)
    (hn : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) :
    IsDedekindDomain Γ(Y, f ⁻¹ᵁ U) := by
  have := nonempty_preimage f U
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have hnoe : IsNoetherianRing Γ(Y, f ⁻¹ᵁ U) :=
    IsLocallyNoetherian.component_noetherian ⟨_, hU.preimage f⟩
  have hnormal := normal_sections (hU.preimage f) hn
  let := (f.app U).hom.toAlgebra
  have := finite_sections f hU
  have := dimension_sections hU hdim
  have : Ring.DimensionLEOne Γ(X, U) :=
    ⟨fun h hp => hp.isMaximal_of_ne_bot h⟩
  have h1 := Ring.DimensionLEOne.of_isIntegral Γ(X, U) Γ(Y, f ⁻¹ᵁ U)
  exact { hnoe, hnormal, h1, (inferInstance : IsDomain Γ(Y, f ⁻¹ᵁ U)) with }

end Liu1912.CurveScheme
