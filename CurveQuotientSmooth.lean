module

public import CurveNormalSmooth
public import CurveQuotientFinite
public import CurveSchemeSmooth

/-! Smoothness of the actual quotient in Lemma 19.4(3).
Each nonempty chart is the spectrum of a Dedekind domain. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory Fibre.Affine

theorem smooth_spec_of_dedekind {R : CommRingCat.{0}} [IsDedekindDomain R]
    (π : Spec R ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π] : Smooth π := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective π
  let _ := φ.hom.toAlgebra
  have : RingHom.FiniteType φ.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp inferInstance
  have : Algebra.FiniteType ℂ R := this
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (smooth_of_dedekind (A := R) ℂ)

open CurveQuotient

variable {X Y : Scheme.{0}} {G : Type} [Group G] (ρ : G →* Aut Y)
    (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    (I : Type) [MulAction G I] [Finite G] [Finite I] [AlgebraicGeometry.IsFinite f]
    [MulAction.IsPretransitive G I] [Nonempty I]
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.Surjective f] (π : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π]

theorem smooth_quotient_of_normal (hdim : topologicalKrullDim X ≤ 1)
    (hn : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) :
    Smooth (toBase ρ f hf I ≫ π) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := toBase_finite ρ f hf I
  have : IsZariskiLocalAtSource @Smooth.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth)
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth) (cover ρ f hf I)
  intro U
  change X.affineOpens at U
  change Smooth (chart ρ f hf I U ≫ toBase ρ f hf I ≫ π)
  by_cases hu : Nonempty U.1
  · let _ := (f.app U.1).hom.toAlgebra
    let _ := deckAction ρ (stable_preimage ρ f hf U.1)
    have := deck_scalar ρ f hf U.1
    have := finite_sections f U.2
    have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
    have := dimension_sections U.2 hdim
    have : Ring.DimensionLEOne Γ(X, U.1) := ⟨fun h hp => hp.isMaximal_of_ne_bot h⟩
    have := dedekind_above f U.2 hdim hn
    have : IsDedekindDomain (ring ρ f hf I U.1) :=
      quotient_dedekind G Γ(X, U.1) Γ(Y, f ⁻¹ᵁ U.1) I
    exact smooth_spec_of_dedekind _
  · rw [Smooth.iff_forall_exists_isStandardSmooth]
    intro z
    exact (hu ⟨U.2.isoSpec.inv (Spec.map ((baseMap ρ f hf I).app (.op U.1)) z)⟩).elim

theorem smooth_quotient [Smooth (f ≫ π)] (hdim : topologicalKrullDim X ≤ 1) :
    Smooth (toBase ρ f hf I ≫ π) :=
  smooth_quotient_of_normal ρ f hf I π hdim (smooth_normal_above π f hdim)

end Liu1912.CurveScheme
