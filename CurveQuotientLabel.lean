/-
Copyright (c) 2025 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-Mathlib.
Adapted from Mathlib.AlgebraicGeometry.Normalization to glue the
labelled invariant rings and the individual projections.
-/
module

public import CurveQuotientGlue

/-! The global maps of p. 384, c' ↦ λ c'. Their restriction to each
affine chart of the base is projection on the λ-coordinate. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory Limits Scheme.AffineZariskiSite CurveScheme Fibre.Affine
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] (ρ : G →* Aut Y)
  (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (I : Type) [MulAction G I] [Finite G] [Finite I] [IsAffineHom f]

open Scheme
variable {I}

def localLabel (U : X.Opens) (j : I) :
    (f ⁻¹ᵁ U).toScheme ⟶ Spec (ring ρ f hf I U) :=
  letI := (f.app U).hom.toAlgebra
  letI := deckAction ρ (stable_preimage ρ f hf U)
  letI := deck_scalar ρ f hf U
  CurveSpec.chartSheet G Γ(X, U) (f ⁻¹ᵁ U) j

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
def label (j : I) : Y ⟶ quotient ρ f hf I :=
  Scheme.OpenCover.glueMorphismsOfLocallyDirected
    ((directedCover X).pullback₁ f)
    (fun U => (pullbackRestrictIsoRestrict f _).hom ≫ localLabel ρ f hf U.1 j ≫
      chart ρ f hf I U) fun {U V : X.AffineZariskiSite} i => by
  have h : (pullbackRestrictIsoRestrict f U.1).inv ≫
      Cover.trans ((directedCover X).pullback₁ f) i ≫
      (pullbackRestrictIsoRestrict f V.1).hom = Y.homOfLE
        (f.preimage_mono (toOpens_mono i.1.1)) := by
    rw [← cancel_mono (Scheme.Opens.ι _)]
    simp +instances [Cover.trans, Cover.locallyDirectedPullbackCover]
  unfold localLabel CurveSpec.chartSheet CurveSpec.sheet
  rw [← Iso.inv_comp_eq, reassoc_of% h, Category.assoc (f ⁻¹ᵁ V.1).toSpecΓ,
    Category.assoc (f ⁻¹ᵁ U.1).toSpecΓ, ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc,
    ← Spec.map_comp_assoc]
  dsimp [chart, cover]
  rw [← colimit.w (glueData ρ f hf I).functor i]
  dsimp [glueData, relativeGluingData]
  rw [← Spec.map_comp_assoc]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
@[reassoc]
theorem ι_label (U : X.affineOpens) (j : I) :
    (f ⁻¹ᵁ U.1).ι ≫ label ρ f hf j = localLabel ρ f hf U.1 j ≫ chart ρ f hf I U := by
  rw [← cancel_epi (pullbackRestrictIsoRestrict f U.1).hom, ← Category.assoc]
  trans ((directedCover X).pullback₁ f).f U ≫ label ρ f hf j
  · congr 1
    simp
  delta label
  generalize_proofs _ _ _ _ H
  exact Scheme.OpenCover.map_glueMorphismsOfLocallyDirected _ _ H _

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem label_toBase (j : I) :
    label ρ f hf j ≫ toBase ρ f hf I = f := by
  refine Scheme.Cover.hom_ext (Y.openCoverOfIsOpenCover _
    (.comap (iSup_affineOpens_eq_top X) f.base.1)) _ _ fun U => ?_
  refine (ι_label_assoc ρ f hf _ _ _).trans ?_
  rw [chart_toBase]
  let _ := (f.app U.1).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U.1)
  have := deck_scalar ρ f hf U.1
  exact CurveSpec.chartSheet_to_curve G f U.2 j

theorem label_deck (g : G) (j : I) :
    (ρ g).asIso.hom ≫ label ρ f hf (g • j) = label ρ f hf j := by
  refine Scheme.Cover.hom_ext (Y.openCoverOfIsOpenCover _
    (.comap (iSup_affineOpens_eq_top X) f.base.1)) _ _ fun U => ?_
  change (f ⁻¹ᵁ U.1).ι ≫ _ = (f ⁻¹ᵁ U.1).ι ≫ _
  let r := (ρ g).asIso.hom.resLE (f ⁻¹ᵁ U.1) (f ⁻¹ᵁ U.1) (stable_preimage ρ f hf U.1 g)
  have hr : r ≫ (f ⁻¹ᵁ U.1).ι = (f ⁻¹ᵁ U.1).ι ≫ (ρ g).asIso.hom := by simp [r]
  rw [← Category.assoc, ← hr, Category.assoc, ι_label ρ f hf U, ι_label ρ f hf U,
    ← Category.assoc]
  exact congrArg (· ≫ chart ρ f hf I U) (CurveSpec.chartSheet_deck ρ f hf U.1 g j)

end Liu1912.CurveQuotient

