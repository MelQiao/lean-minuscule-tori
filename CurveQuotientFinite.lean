/-
Copyright (c) 2025 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-Mathlib.
Adapted from Mathlib.AlgebraicGeometry.Normalization to glue the
labelled invariant rings and the individual projections.
-/
module

public import CurveQuotientLabel
public import CurveSchemeCover

/-! The quotient and its labels are finite. Transitivity gives a
surjective map for each label and integrality of the quotient. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory Limits Scheme.AffineZariskiSite CurveScheme Fibre.Affine
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] (ρ : G →* Aut Y)
  (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (I : Type) [MulAction G I] [Finite G] [Finite I] [AlgebraicGeometry.IsFinite f] [MulAction.IsPretransitive G I]

open Scheme

set_option backward.isDefEq.respectTransparency false in
theorem toBase_finite [IsLocallyNoetherian X] [Nonempty I] :
    AlgebraicGeometry.IsFinite (toBase ρ f hf I) := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @AlgebraicGeometry.IsFinite) _
    (iSup_affineOpens_eq_top _)]
  intro U
  let e := IsOpenImmersion.isoOfRangeEq (toBase ρ f hf I ⁻¹ᵁ U).ι (chart ρ f hf I U)
    (by simpa using congr($(toBase_preimage ρ f hf I U).1))
  rw [← MorphismProperty.cancel_left_of_respectsIso @AlgebraicGeometry.IsFinite e.inv,
    ← MorphismProperty.cancel_right_of_respectsIso @AlgebraicGeometry.IsFinite _ U.2.isoSpec.hom]
  have h : ((baseMap ρ f hf I).app (.op U)).hom.Finite := by
    let _ := (f.app U).hom.toAlgebra
    let _ := deckAction ρ (stable_preimage ρ f hf U)
    have := deck_scalar ρ f hf U
    have := finite_sections f U.2
    have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
    exact RingHom.finite_algebraMap.mpr (quotient_finite G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) I)
  convert! (AlgebraicGeometry.IsFinite.SpecMap_iff _).mpr h
  rw [← cancel_mono U.2.fromSpec]
  simp [IsAffineOpen.isoSpec_hom, e, chart_toBase]

variable {I}

theorem label_surjective (j : I) : AlgebraicGeometry.Surjective (label ρ f hf j) := by
  constructor
  intro z
  obtain ⟨U, t, rfl⟩ := (cover ρ f hf I).exists_eq z
  change X.affineOpens at U
  have ht : AlgebraicGeometry.Surjective (localLabel ρ f hf U.1 j) := by
    let _ := (f.app U.1).hom.toAlgebra
    let _ := deckAction ρ (stable_preimage ρ f hf U.1)
    have := deck_scalar ρ f hf U.1
    have := finite_sections f U.2
    exact CurveSpec.chartSheet_surjective G Γ(X, U.1) _ (U.2.preimage f) j
  obtain ⟨y, hy⟩ := (localLabel ρ f hf U.1 j).surjective t
  exact ⟨(f ⁻¹ᵁ U.1).ι y, (congrArg (fun k : (f ⁻¹ᵁ U.1).toScheme ⟶ quotient ρ f hf I =>
    k y) (ι_label ρ f hf U j)).trans (congrArg (chart ρ f hf I U) hy)⟩

theorem label_finite [IsLocallyNoetherian X] (j : I) :
    AlgebraicGeometry.IsFinite (label ρ f hf j) := by
  have : Nonempty I := ⟨j⟩
  have := toBase_finite ρ f hf I
  have : AlgebraicGeometry.IsFinite (label ρ f hf j ≫ toBase ρ f hf I) := by
    rw [label_toBase]
    infer_instance
  exact AlgebraicGeometry.IsFinite.of_comp _ (toBase ρ f hf I)

variable (I) [Nonempty I]

omit [MulAction.IsPretransitive G I] in
theorem toBase_surjective [AlgebraicGeometry.Surjective f] :
    AlgebraicGeometry.Surjective (toBase ρ f hf I) := by
  obtain ⟨j⟩ := ‹Nonempty I›
  constructor
  intro x
  obtain ⟨y, rfl⟩ := f.surjective x
  exact ⟨label ρ f hf j y, congrArg (fun k : Y ⟶ X => k y) (label_toBase ρ f hf j)⟩

set_option backward.isDefEq.respectTransparency false in
theorem quotient_integral [AlgebraicGeometry.IsIntegral Y] :
    AlgebraicGeometry.IsIntegral (quotient ρ f hf I) := by
  obtain ⟨j⟩ := ‹Nonempty I›
  have := label_surjective ρ f hf j
  have : IrreducibleSpace (quotient ρ f hf I) :=
    Function.Surjective.irreducibleSpace (label ρ f hf j).continuous (label ρ f hf j).surjective
  have : AlgebraicGeometry.IsReduced (quotient ρ f hf I) := by
    rw [AlgebraicGeometry.IsReduced.iff_of_openCover _ (cover ρ f hf I)]
    intro U
    change X.affineOpens at U
    change AlgebraicGeometry.IsReduced (Spec (ring ρ f hf I U.1))
    rw [affine_isReduced_iff]
    let _ := (f.app U.1).hom.toAlgebra
    let _ := deckAction ρ (stable_preimage ρ f hf U.1)
    have := deck_scalar ρ f hf U.1
    exact isReduced_of_injective (projection G j).toRingHom
      (injective_projection G Γ(X, U.1) Γ(Y, f ⁻¹ᵁ U.1) I j)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Liu1912.CurveQuotient

