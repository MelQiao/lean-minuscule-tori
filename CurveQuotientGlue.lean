/-
Copyright (c) 2025 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-Mathlib.
Adapted from Mathlib.AlgebraicGeometry.Normalization to glue the
labelled invariant rings and the individual projections.
-/
module

public import CurveInvariantAway
public import CurveQuotientDiagram

/-! Construction 19.3(2). Glue spectra of diagonal invariants over the
base. On any affine open of X the resulting map has exactly the given
invariant ring, including over the branch locus. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory Limits Scheme.AffineZariskiSite CurveScheme Fibre.Affine
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] (ρ : G →* Aut Y)
  (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (I : Type) [MulAction G I] [Finite G] [Finite I] [IsAffineHom f]

set_option backward.isDefEq.respectTransparency false in
theorem compatible :
    ((toOpensFunctor X).op.whiskerLeft (baseMap ρ f hf I)).Coequifibered := by
  refine coequifibered_iff_forall_isLocalizationAway.mpr fun U r => ?_
  let _ := (f.app U.1).hom.toAlgebra
  let _ := (f.app (X.basicOpen r)).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U.1)
  let _ := deckAction ρ (stable_preimage ρ f hf (X.basicOpen r))
  have := deck_scalar ρ f hf U.1
  have := deck_scalar ρ f hf (X.basicOpen r)
  exact invariant_away G (res f (X.basicOpen_le r)) (f.app U.1 r)
    (restrict ρ f hf I (X.basicOpen_le r))
    ((baseMap ρ f hf I).app (.op U.1) r) (deck_res ρ f hf _)
    (fun g => by
      change g • algebraMap Γ(X, U.1) Γ(Y, f ⁻¹ᵁ U.1) r = _
      rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one, ← Algebra.algebraMap_eq_smul_one]
      rfl)
    (res_away f U.2 r) (fun _ _ => rfl) (fun _ => rfl)

def glueData := relativeGluingData (compatible ρ f hf I)

instance : ((glueData ρ f hf I).functor ⋙ Scheme.forget).IsLocallyDirected :=
  Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..

def quotient : Scheme := (glueData ρ f hf I).glued

def cover : (quotient ρ f hf I).OpenCover := (glueData ρ f hf I).cover

def toBase : quotient ρ f hf I ⟶ X := (glueData ρ f hf I).toBase

abbrev chart (U : X.affineOpens) : Spec (ring ρ f hf I U.1) ⟶ quotient ρ f hf I :=
  (cover ρ f hf I).f U

instance chart_open (U : X.affineOpens) : IsOpenImmersion (chart ρ f hf I U) :=
  (cover ρ f hf I).map_prop U

@[reassoc]
theorem chart_toBase (U : X.affineOpens) :
    chart ρ f hf I U ≫ toBase ρ f hf I =
      Spec.map ((baseMap ρ f hf I).app (.op U.1)) ≫ U.2.fromSpec :=
  colimit.ι_desc _ _

set_option backward.isDefEq.respectTransparency.types false in
theorem toBase_preimage (U : X.affineOpens) :
    toBase ρ f hf I ⁻¹ᵁ U = (chart ρ f hf I U).opensRange := by
  simpa using! (glueData ρ f hf I).toBase_preimage_eq_opensRange_ι U

end Liu1912.CurveQuotient

