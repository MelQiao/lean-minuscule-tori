module

public import CurveSchemeAction
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

/-! A field map over the base preserves the sections over the inverse image
of every affine open of the base of a finite normal cover. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme.Extend
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  (hn : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
  (σ : Y.functionField →+* Y.functionField)
  (hs : ∀ x, σ (genericPull f x) = genericPull f x)
  {U W : X.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W)

include hn hs hU in
theorem exists_sectionPull :
    ∃ u : Γ(Y, f ⁻¹ᵁ U) ⟶ Γ(Y, f ⁻¹ᵁ U), f.app U ≫ u = f.app U ∧
      ∀ [Nonempty U] (a : Γ(Y, f ⁻¹ᵁ U)),
        letI := nonempty_preimage f U
        algebraMap Γ(Y, f ⁻¹ᵁ U) Y.functionField (u a) =
          σ (algebraMap Γ(Y, f ⁻¹ᵁ U) Y.functionField a) := by
  by_cases h : Nonempty U
  · have := nonempty_preimage f U
    have := functionField_isFractionRing_of_isAffineOpen Y _ (hU.preimage f)
    have := normal_sections (hU.preimage f) hn
    let _ := (genericPull f).toAlgebra
    let _ := (f.app U).hom.toAlgebra
    have : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := finite_sections f hU
    let _ := ((Y.germToFunctionField _).hom.comp (f.app U).hom).toAlgebra
    have : IsScalarTower Γ(X, U) Γ(Y, f ⁻¹ᵁ U) Y.functionField :=
      IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower Γ(X, U) X.functionField Y.functionField := by
      apply IsScalarTower.of_algebraMap_eq
      intro a
      have e := genericPull_apply f (U := U) (V := f ⁻¹ᵁ U) le_rfl a
      rw [Scheme.Hom.appLE_eq_app] at e
      exact e.symm
    let s : Y.functionField →ₐ[X.functionField] Y.functionField :=
      { σ with commutes' := hs }
    let u := galRestrict' Γ(X, U) Γ(Y, f ⁻¹ᵁ U) Γ(Y, f ⁻¹ᵁ U) s
    refine ⟨CommRingCat.ofHom u.toRingHom, ?_, fun a =>
      algebraMap_galRestrict'_apply Γ(X, U) Γ(Y, f ⁻¹ᵁ U) Γ(Y, f ⁻¹ᵁ U) s a⟩
    ext a
    exact u.commutes a
  · exact ⟨𝟙 _, Category.comp_id _, by intro t; exact (h t).elim⟩

def sectionPull : Γ(Y, f ⁻¹ᵁ U) ⟶ Γ(Y, f ⁻¹ᵁ U) :=
  (exists_sectionPull f hn σ hs hU).choose

theorem app_sectionPull :
    f.app U ≫ sectionPull f hn σ hs hU = f.app U :=
  (exists_sectionPull f hn σ hs hU).choose_spec.1

theorem sectionPull_apply [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] (a : Γ(Y, f ⁻¹ᵁ U)) :
    algebraMap Γ(Y, f ⁻¹ᵁ U) Y.functionField (sectionPull f hn σ hs hU a) =
      σ (algebraMap Γ(Y, f ⁻¹ᵁ U) Y.functionField a) :=
  (exists_sectionPull f hn σ hs hU).choose_spec.2 a

omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f] in
theorem empty_sections (h : ¬ Nonempty U) : Subsingleton Γ(Y, f ⁻¹ᵁ U) := by
  have e : U = ⊥ := SetLike.ext' (Set.not_nonempty_iff_eq_empty.mp (by simpa using h))
  rw [e, Scheme.Hom.preimage_bot]
  infer_instance

theorem eq_sectionPull (u : Γ(Y, f ⁻¹ᵁ U) ⟶ Γ(Y, f ⁻¹ᵁ U))
    (hu : ∀ [Nonempty U] (a : Γ(Y, f ⁻¹ᵁ U)),
      letI := nonempty_preimage f U
      algebraMap Γ(Y, f ⁻¹ᵁ U) Y.functionField (u a) =
        σ (algebraMap Γ(Y, f ⁻¹ᵁ U) Y.functionField a)) :
    u = sectionPull f hn σ hs hU := by
  ext a
  by_cases h : Nonempty U
  · have := nonempty_preimage f U
    exact Y.germToFunctionField_injective _ ((hu a).trans (sectionPull_apply f hn σ hs hU a).symm)
  · have := empty_sections f h
    exact Subsingleton.elim _ _

theorem sectionPull_naturality (i : U ≤ W) :
    sectionPull f hn σ hs hW ≫ Y.presheaf.map (homOfLE (f.preimage_mono i)).op =
      Y.presheaf.map (homOfLE (f.preimage_mono i)).op ≫ sectionPull f hn σ hs hU := by
  ext a
  by_cases h : Nonempty U
  · have : Nonempty W := h.map fun x => ⟨x.val, i x.property⟩
    have := nonempty_preimage f U
    have := nonempty_preimage f W
    have e (b : Γ(Y, f ⁻¹ᵁ W)) :
        algebraMap Γ(Y, f ⁻¹ᵁ U) Y.functionField
            (Y.presheaf.map (homOfLE (f.preimage_mono i)).op b) =
          algebraMap Γ(Y, f ⁻¹ᵁ W) Y.functionField b :=
      TopCat.Presheaf.germ_res_apply Y.presheaf _ (genericPoint Y)
        (((genericPoint_spec Y).mem_open_set_iff (f ⁻¹ᵁ U).isOpen).mpr (by simpa using ‹Nonempty (f ⁻¹ᵁ U)›)) b
    apply (show Function.Injective (algebraMap Γ(Y, f ⁻¹ᵁ U) Y.functionField)
      from Y.germToFunctionField_injective _)
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply, e, sectionPull_apply,
      sectionPull_apply, e]
  · have := empty_sections f h
    exact Subsingleton.elim _ _

end Liu1912.CurveScheme.Extend
