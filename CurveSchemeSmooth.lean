module

public import CurveSchemeCover
public import CurveSmoothLocal
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Normality of smooth integral curves. After passing to a standard smooth
chart, going down bounds the height of the contracted prime in a polynomial
ring. Étaleness makes its extension the maximal ideal in the local ring. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory

theorem etale_dedekind {R A : Type} [CommRing R] [CommRing A] [IsDomain R]
    [UniqueFactorizationMonoid R] [IsNoetherianRing R] [IsDomain A] [IsNoetherianRing A]
    [Ring.KrullDimLE 1 A] (g : R →+* A) (hg : g.Etale) :
    IsDedekindDomain A := by
  let _ := g.toAlgebra
  have : Algebra.Etale R A := hg
  refine isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mpr ⟨inferInstance, ?_⟩
  intro q hq _
  apply ((IsDiscreteValuationRing.TFAE (Localization.AtPrime q)
    (IsLocalization.AtPrime.not_isField A hq (Localization.AtPrime q))).out 5 1).mp
  obtain ⟨_, h⟩ := etale_generator (R := R) q
  change (IsLocalRing.maximalIdeal (Localization.AtPrime q)).IsPrincipal
  rw [h]
  infer_instance

theorem smooth_normal {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] (hdim : topologicalKrullDim X ≤ 1) (x : X) :
    IsIntegrallyClosed (X.presheaf.stalk x) := by
  obtain ⟨U, _, V, hV, hx, e, h⟩ := Smooth.exists_isStandardSmooth π x
  have hu : U = ⊤ := by
    apply top_unique
    intro z _
    rw [Subsingleton.elim z (π x)]
    exact e hx
  subst U
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have := dimension_sections hV hdim
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let _ : Field Γ(Spec (.of ℂ), ⊤) :=
    ((Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.isField (Field.toIsField ℂ)).toField
  obtain ⟨n, g, _, hg⟩ := h.exists_etale_mvPolynomial
  have := etale_dedekind g hg
  let y : V := ⟨x, hx⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf y
  have := hV.isLocalization_stalk y
  exact isIntegrallyClosed_of_isLocalization _ _
    (hV.primeIdealOf y).asIdeal.primeCompl_le_nonZeroDivisors

/-- For a finite map the dimension bound on the base suffices. -/
theorem smooth_normal_above {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] (π : X ⟶ Spec (.of ℂ)) (f : Y ⟶ X)
    [AlgebraicGeometry.IsFinite f] [Smooth (f ≫ π)]
    (hdim : topologicalKrullDim X ≤ 1) (y : Y) :
    IsIntegrallyClosed (Y.presheaf.stalk y) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hy, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f y)) isOpen_univ
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  have : Nonempty U := ⟨⟨f y, hy⟩⟩
  have : Nonempty V := ⟨⟨y, hy⟩⟩
  let _ := (f.app U).hom.toAlgebra
  have := dimension_sections hU hdim
  have : Ring.DimensionLEOne Γ(X, U) := ⟨fun h hp => hp.isMaximal_of_ne_bot h⟩
  have : Module.Finite Γ(X, U) Γ(Y, V) := finite_sections f hU
  have := Ring.DimensionLEOne.of_isIntegral Γ(X, U) Γ(Y, V)
  have hvdim : topologicalKrullDim V.toScheme ≤ 1 := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ hV.isoSpec.hom.homeomorph.isHomeomorph]
    change topologicalKrullDim (PrimeSpectrum Γ(Y, V)) ≤ 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    simpa only [Ring.KrullDimLE, Order.krullDimLE_iff, ringKrullDim, Nat.cast_one] using
      (inferInstance : Ring.KrullDimLE 1 Γ(Y, V))
  let z : V := ⟨y, hy⟩
  exact (smooth_normal (V.ι ≫ f ≫ π) hvdim z).of_equiv
    (V.stalkIso z).commRingCatIsoToRingEquiv

end Liu1912.CurveScheme
