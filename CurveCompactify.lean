module

public import CurveNormalOpen
public import CurveNormalSmooth
public import CurveFromOpen

/-! Construct a smooth proper model for a connected finite étale cover
of a nonempty open of the base. The cover need not yet be Galois. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {X V : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π]
    [ConnectedSpace X] (hdim : topologicalKrullDim X = 1)
    {U : X.Opens} (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Etale p]

include π hdim p in
omit [Etale p] in
theorem regular_noetherian : AlgebraicGeometry.IsIntegral X ∧
    AlgebraicGeometry.IsNoetherian X ∧ AlgebraicGeometry.IsNoetherian V := by
  have : CompactSpace X := compactSpace_of_universallyClosed π
  have : AlgebraicGeometry.IsNoetherian X := { LocallyOfFiniteType.isLocallyNoetherian π with }
  have := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : CompactSpace V := (quasiCompact_iff_compactSpace p).mp inferInstance
  exact ⟨integral_of_smooth_connected π hdim.le, inferInstance,
    { LocallyOfFiniteType.isLocallyNoetherian (p ≫ U.ι ≫ π) with }⟩

include π hdim in
theorem compactify [ConnectedSpace V] :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X) (i : V ⟶ Y),
      IsOpenImmersion i ∧ DenseRange i ∧ i ≫ f = p ≫ U.ι ∧
      AlgebraicGeometry.IsFinite f ∧ Smooth (f ≫ π) ∧ IsProper (f ≫ π) := by
  obtain ⟨_, _, _⟩ := regular_noetherian π hdim p
  have : Nonempty U := ⟨p (Classical.arbitrary V)⟩
  have : AlgebraicGeometry.IsIntegral U.toScheme := inferInstance
  have : IsDominant p := ⟨p.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have : AlgebraicGeometry.Surjective p := inferInstance
  have hd := dimension_of_quasi_finite (p ≫ U.ι) hdim.le
  have := integral_of_smooth_connected ((p ≫ U.ι) ≫ π) hd
  have hn := smooth_normal ((p ≫ U.ι) ≫ π) hd
  obtain ⟨hq, he⟩ := normalization_field p
  let q := p ≫ U.ι
  have := normalization_finite π hdim.le q hq he hn
  have hdimY := dimension_of_quasi_finite q.fromNormalization hdim.le
  refine ⟨q.normalization, q.fromNormalization, q.toNormalization, normalization_open p,
    (isDominant_iff _).mp inferInstance, q.toNormalization_fromNormalization, inferInstance,
    normal_smooth _ hdimY (normalization_normal π hdim.le q hq he hn), inferInstance⟩

end Liu1912.CurveScheme
