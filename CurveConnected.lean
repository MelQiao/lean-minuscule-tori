module

public import CurveSchemeSmooth
public import Mathlib.AlgebraicGeometry.Stalk

/-! Connected smooth curves of dimension at most one are integral.
This avoids taking irreducibility in addition to connectedness in Lemma 19.4. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {X : Scheme.{0}}

theorem smooth_stalk_domain (π : X ⟶ Spec (.of ℂ)) [Smooth π]
    (hdim : topologicalKrullDim X ≤ 1) (x : X) :
    IsDomain (X.presheaf.stalk x) := by
  obtain ⟨U, _, V, hV, hx, e, h⟩ := Smooth.exists_isStandardSmooth π x
  have hu : U = ⊤ := by
    apply top_unique
    intro z _
    rw [Subsingleton.elim z (π x)]
    exact e hx
  subst U
  have := dimension_sections hV hdim
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let _ : Field Γ(Spec (.of ℂ), ⊤) :=
    ((Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.isField (Field.toIsField ℂ)).toField
  obtain ⟨n, g, _, hg⟩ := h.exists_etale_mvPolynomial
  let _ := g.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin n) Γ(Spec (.of ℂ), ⊤)) Γ(X, V) := hg
  let y : V := ⟨x, hx⟩
  let q := (hV.primeIdealOf y).asIdeal
  have := etale_local_domain (MvPolynomial (Fin n) Γ(Spec (.of ℂ), ⊤)) q
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf y
  have := hV.isLocalization_stalk y
  let ι := IsLocalization.algEquiv q.primeCompl (X.presheaf.stalk x) (Localization.AtPrime q)
  exact ι.injective.isDomain ι.toRingEquiv.toRingHom

theorem component_at_domain (x : X) [IsDomain (X.presheaf.stalk x)] {Z : Set X}
    (hZ : Z ∈ irreducibleComponents X) (hx : x ∈ Z) :
    Z = closure (Set.range (X.fromSpecStalk x)) := by
  have hr : IsIrreducible (Set.range (X.fromSpecStalk x)) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (X.fromSpecStalk x).continuous.continuousOn
  have le : Z ⊆ closure (Set.range (X.fromSpecStalk x)) := by
    have h := hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hZ)
    calc
      Z = closure {hZ.1.genericPoint} := h.symm
      _ ⊆ closure (Set.range (X.fromSpecStalk x)) := by
        rw [Scheme.range_fromSpecStalk]
        exact closure_mono (Set.singleton_subset_iff.mpr (h.specializes hx))
  exact le.antisymm (hZ.2 hr.closure le)

theorem integral_of_stalk_domains [NoetherianSpace X] [ConnectedSpace X]
    [∀ x : X, IsDomain (X.presheaf.stalk x)] : AlgebraicGeometry.IsIntegral X := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let Z := irreducibleComponent x
  have hz : Z ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents x
  have he : Zᶜ = ⋃₀ (irreducibleComponents X \ {Z}) := by
    ext y
    constructor
    · intro hy
      refine ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y,
        fun h => hy ?_⟩, mem_irreducibleComponent⟩
      rw [← show irreducibleComponent y = Z from h]
      exact mem_irreducibleComponent
    · rintro ⟨W, ⟨hw, hne⟩, hy⟩ (hyz : y ∈ Z)
      exact hne ((component_at_domain y hw hy).trans (component_at_domain y hz hyz).symm)
  have ho : IsOpen Z := by
    rw [← isClosed_compl_iff, he, Set.sUnion_eq_biUnion]
    exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun W hW => isClosed_of_mem_irreducibleComponents W hW.1
  have hu := IsClopen.eq_univ ⟨isClosed_of_mem_irreducibleComponents Z hz, ho⟩ hz.1.nonempty
  have hi : IsIrreducible (Set.univ : Set X) := hu ▸ hz.1
  have : IrreducibleSpace X := { isPreirreducible_univ := hi.2, toNonempty := ⟨x⟩ }
  have : AlgebraicGeometry.IsReduced X := isReduced_of_isReduced_stalk X
  exact isIntegral_of_irreducibleSpace_of_isReduced X

theorem integral_of_smooth_connected (π : X ⟶ Spec (.of ℂ)) [Smooth π] [CompactSpace X]
    [ConnectedSpace X] (hdim : topologicalKrullDim X ≤ 1) : AlgebraicGeometry.IsIntegral X := by
  have : AlgebraicGeometry.IsNoetherian X := { LocallyOfFiniteType.isLocallyNoetherian π with }
  have : ∀ x : X, IsDomain (X.presheaf.stalk x) := smooth_stalk_domain π hdim
  exact integral_of_stalk_domains

end Liu1912.CurveScheme
