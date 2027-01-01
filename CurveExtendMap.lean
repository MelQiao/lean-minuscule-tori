module

public import CurveExtendSections
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski

/-! Glue the integral restrictions on inverse images of base affine opens. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme.Extend
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.AffineZariskiSite

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  (hn : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
  (σ : Y.functionField →+* Y.functionField)
  (hs : ∀ x, σ (genericPull f x) = genericPull f x)
  {U : X.Opens} (hU : IsAffineOpen U)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
def extend : Y ⟶ Y :=
  Scheme.OpenCover.glueMorphismsOfLocallyDirected
    ((directedCover X).pullback₁ f)
    (fun U => (pullbackRestrictIsoRestrict f U.1).hom ≫ (f ⁻¹ᵁ U.1).toSpecΓ ≫
      Spec.map (sectionPull f hn σ hs U.2) ≫ (U.2.preimage f).fromSpec)
    fun {U W : X.AffineZariskiSite} i => by
      have e : (pullbackRestrictIsoRestrict f U.1).inv ≫
          Scheme.Cover.trans ((directedCover X).pullback₁ f) i ≫
          (pullbackRestrictIsoRestrict f W.1).hom = Y.homOfLE
            (f.preimage_mono (toOpens_mono i.1.1)) := by
        rw [← cancel_mono (Scheme.Opens.ι _)]
        simp +instances [Scheme.Cover.trans, Scheme.Cover.locallyDirectedPullbackCover]
      rw [← Iso.inv_comp_eq, reassoc_of% e,
        ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc, ← Spec.map_comp_assoc,
        sectionPull_naturality f hn σ hs U.2 W.2 (toOpens_mono i.1.1), Spec.map_comp_assoc,
        IsAffineOpen.map_fromSpec _ (U.2.preimage f)]

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
theorem ι_extend :
    (f ⁻¹ᵁ U).ι ≫ extend f hn σ hs = (f ⁻¹ᵁ U).toSpecΓ ≫
      Spec.map (sectionPull f hn σ hs hU) ≫ (hU.preimage f).fromSpec := by
  rw [← cancel_epi (pullbackRestrictIsoRestrict f U).hom, ← Category.assoc]
  trans ((directedCover X).pullback₁ f).f ⟨U, hU⟩ ≫ extend f hn σ hs
  · congr 1; simp
  delta extend
  generalize_proofs
  exact Scheme.OpenCover.map_glueMorphismsOfLocallyDirected _ _ (by assumption) _

@[reassoc]
theorem fromSpec_extend :
    (hU.preimage f).fromSpec ≫ extend f hn σ hs =
      Spec.map (sectionPull f hn σ hs hU) ≫ (hU.preimage f).fromSpec := by
  rw [← cancel_epi (hU.preimage f).isoSpec.hom, IsAffineOpen.isoSpec_hom,
    IsAffineOpen.toSpecΓ_fromSpec_assoc]
  exact ι_extend f hn σ hs hU

omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  [AlgebraicGeometry.Surjective f] in
theorem hom_ext {Z : Scheme.{0}} {j k : Y ⟶ Z}
    (e : ∀ {U : X.Opens} (hU : IsAffineOpen U),
      (hU.preimage f).fromSpec ≫ j = (hU.preimage f).fromSpec ≫ k) : j = k := by
  refine Scheme.Cover.hom_ext (Y.openCoverOfIsOpenCover _
    (.comap (iSup_affineOpens_eq_top X) f.base.1)) _ _ fun U => ?_
  exact (IsAffineOpen.toSpecΓ_fromSpec_assoc (U.2.preimage f) j).symm.trans
    ((congrArg ((f ⁻¹ᵁ U.1).toSpecΓ ≫ ·) (e U.2)).trans
      (IsAffineOpen.toSpecΓ_fromSpec_assoc (U.2.preimage f) k))

theorem extend_over : extend f hn σ hs ≫ f = f := by
  apply hom_ext f
  intro U hU
  have e := IsAffineOpen.SpecMap_appLE_fromSpec f hU (hU.preimage f) le_rfl
  rw [Scheme.Hom.appLE_eq_app] at e
  rw [fromSpec_extend_assoc f hn σ hs hU, ← e, ← Spec.map_comp_assoc, app_sectionPull f hn σ hs hU]

omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f] in
theorem preimage_stable {j : Y ⟶ Y} (e : j ≫ f = f) (U : X.Opens) :
    f ⁻¹ᵁ U ≤ j ⁻¹ᵁ (f ⁻¹ᵁ U) := by
  intro y hy
  change f (j y) ∈ U
  rw [← Scheme.Hom.comp_apply, e]
  exact hy

theorem eq_extend (j : Y ⟶ Y) [AlgebraicGeometry.Surjective j] (e : j ≫ f = f)
    (hj : genericPull j = σ) : j = extend f hn σ hs := by
  apply hom_ext f
  intro U hU
  have eq : j.appLE _ _ (preimage_stable f e U) = sectionPull f hn σ hs hU := by
    apply eq_sectionPull
    intro h a
    have := nonempty_preimage f U
    rw [← genericPull_apply j (preimage_stable f e U), hj]
  rw [fromSpec_extend f hn σ hs hU, ← eq]
  exact (IsAffineOpen.SpecMap_appLE_fromSpec j (hU.preimage f) (hU.preimage f) _).symm

theorem genericPull_of_eq_extend (j : Y ⟶ Y) [AlgebraicGeometry.Surjective j]
    (e : j = extend f hn σ hs) : genericPull j = σ := by
  subst j
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  have := nonempty_preimage f U
  have := functionField_isFractionRing_of_isAffineOpen Y _ (hU.preimage f)
  let i := preimage_stable f (extend_over f hn σ hs) U
  have e : (extend f hn σ hs).appLE _ _ i = sectionPull f hn σ hs hU := by
    apply Spec.map_injective
    rw [← cancel_mono (hU.preimage f).fromSpec,
      IsAffineOpen.SpecMap_appLE_fromSpec _ _ (hU.preimage f),
      fromSpec_extend f hn σ hs hU]
  apply IsFractionRing.ringHom_ext (A := Γ(Y, f ⁻¹ᵁ U))
  intro a
  rw [genericPull_apply _ i, e, sectionPull_apply f hn σ hs hU]

theorem extend_comp_id (τ : Y.functionField →+* Y.functionField)
    (ht : ∀ x, τ (genericPull f x) = genericPull f x)
    (e : ∀ a, σ (τ a) = a) : extend f hn σ hs ≫ extend f hn τ ht = 𝟙 Y := by
  apply hom_ext f
  intro U hU
  have he : sectionPull f hn τ ht hU ≫ sectionPull f hn σ hs hU = 𝟙 _ := by
    ext a
    by_cases h : Nonempty U
    · have := nonempty_preimage f U
      apply (show Function.Injective (algebraMap Γ(Y, f ⁻¹ᵁ U) Y.functionField)
        from Y.germToFunctionField_injective _)
      rw [CommRingCat.comp_apply, sectionPull_apply f hn σ hs hU,
        sectionPull_apply f hn τ ht hU, e]
      rfl
    · have := empty_sections f h
      exact Subsingleton.elim _ _
  rw [fromSpec_extend_assoc f hn σ hs hU, fromSpec_extend f hn τ ht hU,
    ← Spec.map_comp_assoc, he, Spec.map_id, Category.id_comp, Category.comp_id]

end Liu1912.CurveScheme.Extend
