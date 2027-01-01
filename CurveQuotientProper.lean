module

public import CurveQuotientSmooth
public import CurveDenseDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Dimension and properness of the connected quotient in Lemma 19.4(3). -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace CurveQuotient

variable {X Y : Scheme.{0}}

theorem dimension_one_of_surjective (f : Y ⟶ X) [LocallyQuasiFinite f]
    [AlgebraicGeometry.Surjective f] [AlgebraicGeometry.IsIntegral Y]
    (hdim : topologicalKrullDim X = 1) : topologicalKrullDim Y = 1 := by
  refine le_antisymm (dimension_of_quasi_finite f hdim.le) ?_
  have : Nontrivial X := not_subsingleton_iff_nontrivial.mp fun _ => by
    have h := topologicalKrullDim_zero_of_discreteTopology X
    rw [hdim] at h
    exact one_ne_zero (le_antisymm h zero_le_one)
  have : Nontrivial Y := f.surjective.nontrivial
  obtain ⟨y, hy⟩ := exists_ne (genericPoint Y)
  rw [topologicalKrullDim, Order.one_le_krullDim_iff]
  refine ⟨⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩,
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ Y, isClosed_univ⟩,
    lt_of_le_of_ne (Set.subset_univ _) (fun he => hy ?_)⟩
  have h : closure {y} = Set.univ := congrArg (fun Z : IrreducibleCloseds Y => (Z : Set Y)) he
  exact (isGenericPoint_def.mpr h).eq (genericPoint_spec Y)

variable {G : Type} [Group G] (ρ : G →* Aut Y)
    (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    (I : Type) [MulAction G I] [Finite G] [Finite I] [AlgebraicGeometry.IsFinite f]
    [MulAction.IsPretransitive G I] [Nonempty I]
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.Surjective f] (π : X ⟶ Spec (.of ℂ)) [IsProper π]

theorem quotient_curve [Smooth (f ≫ π)] (hdim : topologicalKrullDim X = 1) :
    AlgebraicGeometry.IsIntegral (quotient ρ f hf I) ∧
    ConnectedSpace (quotient ρ f hf I) ∧ topologicalKrullDim (quotient ρ f hf I) = 1 ∧
    Smooth (toBase ρ f hf I ≫ π) ∧ IsProper (toBase ρ f hf I ≫ π) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := toBase_finite ρ f hf I
  have := toBase_surjective ρ f hf I
  have := quotient_integral ρ f hf I
  exact ⟨inferInstance, inferInstance, dimension_one_of_surjective (toBase ρ f hf I) hdim,
    smooth_quotient ρ f hf I π hdim.le, inferInstance⟩

end Liu1912.CurveScheme
