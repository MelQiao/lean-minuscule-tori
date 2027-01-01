module

public import CurveScheme
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.Basic.Complex.Basic

/-! A nonconstant map from a proper integral curve to a separated integral
curve is finite and surjective. This applies to the smooth projective model
in Liu v3, Construction 19.3(1), without a degree hypothesis. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]

theorem subsingleton_irreducible_closed (hdim : topologicalKrullDim X ≤ 1)
    {Z : Set X} (hc : IsClosed Z) (hi : IsIrreducible Z) (hne : Z ≠ Set.univ) :
    Z.Subsingleton := by
  let z : IrreducibleCloseds X := ⟨Z, hi, hc⟩
  have hmin : IsMin z := by
    refine (Order.krullDim_le_one_iff.mp hdim z).resolve_right fun h => hne ?_
    let t : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
    exact Set.eq_univ_of_univ_subset (h (show z ≤ t from Set.subset_univ Z))
  have gen (x : X) (hx : x ∈ Z) : IsGenericPoint x Z := by
    let c : IrreducibleCloseds X := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    have le : c ≤ z := closure_minimal (Set.singleton_subset_iff.mpr hx) hc
    exact Set.Subset.antisymm le (hmin le)
  exact fun x hx y hy => (gen x hx).eq (gen y hy)

theorem closed_of_ne_generic (hdim : topologicalKrullDim X ≤ 1)
    (x : X) (hx : x ≠ genericPoint X) : IsClosed {x} := by
  have hs := subsingleton_irreducible_closed hdim (isClosed_closure (s := {x}))
    isIrreducible_singleton.closure (fun e => hx ((isGenericPoint_def.mpr e).eq (genericPoint_spec X)))
  exact closure_eq_iff_isClosed.mp (hs.eq_singleton_of_mem (subset_closure (Set.mem_singleton x)))

theorem finite_proper_closed [NoetherianSpace X] (hdim : topologicalKrullDim X ≤ 1)
    {Z : Set X} (hc : IsClosed Z) (hne : Z ≠ Set.univ) : Z.Finite := by
  obtain ⟨S, hS, closed, irred, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  refine hS.sUnion fun s hs => (subsingleton_irreducible_closed hdim (closed s hs)
    (irred s hs) ?_).finite
  rintro rfl
  exact hne (Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem hs))

theorem dominant_of_nonconstant (f : Y ⟶ X) (hdim : topologicalKrullDim X ≤ 1)
    (hne : ∃ y z : Y, f y ≠ f z) : IsDominant f := by
  rw [isDominant_iff, denseRange_iff_closure_range]
  by_contra h
  have hi := (IrreducibleSpace.isIrreducible_univ Y).image f f.continuous.continuousOn
  rw [Set.image_univ] at hi
  obtain ⟨y, z, hyz⟩ := hne
  exact hyz (subsingleton_irreducible_closed hdim isClosed_closure hi.closure h
    (subset_closure ⟨y, rfl⟩) (subset_closure ⟨z, rfl⟩))

variable (π : X ⟶ Spec (.of ℂ)) [IsSeparated π] (f : Y ⟶ X) [IsProper (f ≫ π)]
  (hdim : topologicalKrullDim X = 1) (hdimY : topologicalKrullDim Y ≤ 1)

include π hdim hdimY in
/-- Closed fibres are proper closed subsets of the source. Only the generic
point upstairs can map to a nonclosed point because the map is closed. -/
theorem finite_surjective_of_dominant [IsDominant f] :
    AlgebraicGeometry.IsFinite f ∧ AlgebraicGeometry.Surjective f := by
  have : IsProper f := IsProper.of_comp f π
  have : AlgebraicGeometry.Surjective f := inferInstance
  have : CompactSpace Y := (quasiCompact_iff_compactSpace (f ≫ π)).mp inferInstance
  have : IsNoetherian Y := { __ := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π) }
  have : LocallyQuasiFinite f := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro x
    by_cases hx : IsClosed {x}
    · refine finite_proper_closed hdimY (hx.preimage f.continuous) fun he => ?_
      obtain ⟨y, hy⟩ := f.surjective (genericPoint X)
      have h : f y = x := show y ∈ f ⁻¹' {x} by rw [he]; trivial
      exact closed_ne_generic (by rw [hdim]; exact zero_lt_one) x hx (h.symm.trans hy)
    · refine (Set.finite_singleton (genericPoint Y)).subset fun y hy => ?_
      change f y = x at hy
      by_contra h
      have hc := f.isClosedMap _ (closed_of_ne_generic hdimY y h)
      rw [Set.image_singleton, hy] at hc
      exact hx hc
  exact ⟨IsFinite.of_isProper_of_locallyQuasiFinite f, inferInstance⟩

include π hdim hdimY in
/-- It suffices to exhibit two scheme points with distinct images. -/
theorem finite_surjective_of_nonconstant (hne : ∃ y z : Y, f y ≠ f z) :
    AlgebraicGeometry.IsFinite f ∧ AlgebraicGeometry.Surjective f := by
  have := dominant_of_nonconstant f hdim.le hne
  exact finite_surjective_of_dominant π f hdim hdimY

end Liu1912.CurveScheme
