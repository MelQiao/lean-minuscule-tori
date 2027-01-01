module

public import CurveConnected
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! Liu v3, Construction 19.3(1). A morphism to a proper scheme over the
base extends uniquely from a dense open in a smooth connected proper curve. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {X Y V S : Scheme.{0}}

/-- The local rings of a normal integral curve are valuation rings,
including the field at the generic point. -/
theorem valuation_ring_stalk [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    (hdim : topologicalKrullDim Y ≤ 1)
    (hn : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) (y : Y) :
    ValuationRing (Y.presheaf.stalk y) := by
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial
  let z : U := ⟨y, hy⟩
  have : Nonempty U := ⟨z⟩
  have := dedekind_sections hU hdim hn
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf z
  have := hU.isLocalization_stalk z
  have h := IsLocalization.AtPrime.isDedekindDomain Γ(Y, U)
    (hU.primeIdealOf z).asIdeal (Y.presheaf.stalk y)
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
    (Y.presheaf.stalk y)).out 3 2).mp h

/-- Specializing a partial map at a point and then passing to the fraction
field recovers the generic map. -/
theorem generic_from_stalk [AlgebraicGeometry.IsIntegral Y] (a : Y.PartialMap X)
    (y : Y) (hy : y ∈ a.domain) :
    Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) Y.functionField)) ≫
      a.fromSpecStalkOfMem hy = a.fromFunctionField := by
  let hη := (genericPoint_specializes y).mem_open a.domain.2 hy
  have h : Spec.map (Y.presheaf.stalkSpecializes (genericPoint_specializes y)) ≫
      a.domain.fromSpecStalkOfMem y hy = a.domain.fromSpecStalkOfMem _ hη := by
    rw [← cancel_mono a.domain.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.hom) h)

/-- At every valuation stalk, properness gives a lift over the entire
local spectrum. Finite type spreads the lift to a neighbourhood. -/
theorem mem_domain_of_valuation [AlgebraicGeometry.IsIntegral Y] (σ : Y ⟶ S)
    (π : X ⟶ S) [IsProper π] (a : Y.PartialMap X) [a.IsOver σ π]
    (y : Y) [ValuationRing (Y.presheaf.stalk y)] :
    y ∈ a.toRationalMap.domain := by
  have hv : ValuativeCriterion.Existence π := by
    have h : UniversallyClosed π := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  have hw : a.fromFunctionField ≫ π =
      Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) Y.functionField)) ≫
        Y.fromSpecStalk y ≫ σ := by
    change (a.domain.fromSpecStalkOfMem _ _ ≫ a.hom) ≫ π =
      Spec.map (Y.presheaf.stalkSpecializes (genericPoint_specializes y)) ≫
        Y.fromSpecStalk y ≫ σ
    rw [Category.assoc, a.over σ π, Scheme.Opens.fromSpecStalkOfMem_ι_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
  obtain ⟨g, hg, hg'⟩ :=
    (hv { R := Y.presheaf.stalk y, K := Y.functionField, commSq := ⟨hw⟩, .. }).exists_lift
  let b := Scheme.PartialMap.ofFromSpecStalk σ π g hg'
  have hy : y ∈ b.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk σ π g hg'
  refine Scheme.RationalMap.mem_domain.mpr ⟨b, hy,
    Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
  change b.fromFunctionField = a.fromFunctionField
  rw [← generic_from_stalk b y hy, show b.fromSpecStalkOfMem hy = g from
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk σ π g hg']
  exact hg

/-- A map on a dense open extends to a proper target when every local ring
of the integral source is a valuation ring. The base is separated. -/
theorem extend_dense_to_proper [AlgebraicGeometry.IsIntegral Y] [S.IsSeparated]
    (σ : Y ⟶ S) (π : X ⟶ S) [IsProper π]
    (hv : ∀ y : Y, ValuationRing (Y.presheaf.stalk y))
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
    (p : V ⟶ X) (hp : p ≫ π = i ≫ σ) :
    ∃! f : Y ⟶ X, i ≫ f = p ∧ f ≫ π = σ := by
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from π]
    infer_instance
  have : IsDominant i := ⟨hi⟩
  let a : Y.PartialMap X := ⟨i.opensRange, hi, i.isoOpensRange.inv ≫ p⟩
  have : a.IsOver σ π := by
    constructor
    change (i.isoOpensRange.inv ≫ p) ≫ π = i.opensRange.ι ≫ σ
    rw [Category.assoc, hp, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
  have hd : a.toRationalMap.domain = ⊤ := by
    apply top_unique
    intro y _
    have := hv y
    exact mem_domain_of_valuation σ π a y
  have : IsIso a.toRationalMap.domain.ι := by
    rw [hd]
    change IsIso Y.topIso.hom
    infer_instance
  let b : a.toRationalMap.domain.toScheme ⟶ X := a.toRationalMap.toPartialMap.hom
  let f := inv a.toRationalMap.domain.ι ≫ b
  have hif : i ≫ f = p := by
    have he : a.domain.ι ≫ inv a.toRationalMap.domain.ι = Y.homOfLE a.le_domain_toRationalMap := by
      rw [← cancel_mono a.toRationalMap.domain.ι, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, Scheme.homOfLE_ι]
    have hg : a.domain.ι ≫ f = a.hom := by
      unfold f
      rw [← Category.assoc, he]
      exact a.toPartialMap_toRationalMap_restrict
    change i.opensRange.ι ≫ f = i.isoOpensRange.inv ≫ p at hg
    rw [← i.isoOpensRange_hom_ι, Category.assoc, hg, Iso.hom_inv_id_assoc]
  refine ⟨f, ⟨hif, ?_⟩, fun g hg => ext_of_isDominant i (hg.1.trans hif.symm)⟩
  apply ext_of_isDominant i
  rw [← Category.assoc, hif, hp]

/-- Extension from an arbitrary dense open immersion into a smooth
connected proper complex curve. The target need only be proper. -/
theorem extend_dense_model (σ : Y ⟶ Spec (.of ℂ)) [Smooth σ] [IsProper σ] [ConnectedSpace Y]
    (π : X ⟶ Spec (.of ℂ)) [IsProper π] (hdim : topologicalKrullDim Y ≤ 1)
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
    (p : V ⟶ X) (hp : p ≫ π = i ≫ σ) :
    ∃! f : Y ⟶ X, i ≫ f = p ∧ f ≫ π = σ := by
  have : CompactSpace Y := (quasiCompact_iff_compactSpace σ).mp inferInstance
  have := integral_of_smooth_connected σ hdim
  have := LocallyOfFiniteType.isLocallyNoetherian σ
  exact extend_dense_to_proper σ π (valuation_ring_stalk hdim (smooth_normal σ hdim)) i hi p hp

end Liu1912.CurveScheme
