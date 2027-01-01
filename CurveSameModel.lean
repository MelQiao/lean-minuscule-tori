module

public import CurveAllParameters
public import CurveHitCases

/-! A compatible smooth proper model of the open cover is uniquely
isomorphic to its normalization over the base. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme.FixedBase
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 2450000
set_option backward.isDefEq.respectTransparency false

variable {X Y V : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π]
    [ConnectedSpace X] (hdim : topologicalKrullDim X = 1)
    {U : X.Opens} (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Etale p]
    [ConnectedSpace V] (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f]
    [Smooth (f ≫ π)] [IsProper (f ≫ π)] [AlgebraicGeometry.IsIntegral Y]
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
    (sq : i ≫ f = p ≫ U.ι)

include hi sq in
theorem same_normalization :
    letI := (regular_noetherian π hdim p).2.1
    letI := (regular_noetherian π hdim p).2.2
    let q := p ≫ U.ι
    ∃! e : Y ≅ q.normalization,
      i ≫ e.hom = q.toNormalization ∧ e.hom ≫ q.fromNormalization = f := by
  obtain ⟨_, _, _⟩ := regular_noetherian π hdim p
  have : Nonempty U := ⟨p (Classical.arbitrary V)⟩
  have : AlgebraicGeometry.IsIntegral U.toScheme := inferInstance
  have : IsDominant p := ⟨p.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have : AlgebraicGeometry.Surjective p := inferInstance
  let q := p ≫ U.ι
  have hd := dimension_of_quasi_finite q hdim.le
  have := integral_of_smooth_connected (q ≫ π) hd
  have hn := smooth_normal (q ≫ π) hd
  obtain ⟨hq, he⟩ := normalization_field p
  have := normalization_finite π hdim.le q hq he hn
  have hnDim := dimension_of_quasi_finite q.fromNormalization hdim.le
  have := normal_smooth (q.fromNormalization ≫ π) hnDim
    (normalization_normal π hdim.le q hq he hn)
  have := normalization_open p
  have hdense : DenseRange q.toNormalization := (isDominant_iff _).mp inferInstance
  have hsq : q.toNormalization ≫ q.fromNormalization ≫ π = i ≫ f ≫ π := by
    rw [← Category.assoc, q.toNormalization_fromNormalization, ← Category.assoc, sq]
  obtain ⟨a, ⟨ha, _⟩, _⟩ :=
    extend_dense_model (f ≫ π) (q.fromNormalization ≫ π)
      (dimension_of_quasi_finite f hdim.le) i hi q.toNormalization hsq
  obtain ⟨b, ⟨hb, _⟩, _⟩ :=
    extend_dense_model (q.fromNormalization ≫ π) (f ≫ π) hnDim q.toNormalization hdense i hsq.symm
  have : IsDominant i := ⟨hi⟩
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from π]
    infer_instance
  have : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from (f ≫ π)]
    infer_instance
  have : q.normalization.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from (q.fromNormalization ≫ π)]
    infer_instance
  have h₁ : a ≫ b = 𝟙 Y := ext_of_isDominant i (by
    rw [← Category.assoc, ha, hb, Category.comp_id])
  have h₂ : b ≫ a = 𝟙 q.normalization := ext_of_isDominant q.toNormalization (by
    rw [← Category.assoc, hb, ha, Category.comp_id])
  have h₃ : a ≫ q.fromNormalization = f := ext_of_isDominant i (by
    rw [← Category.assoc, ha, q.toNormalization_fromNormalization, sq])
  exact ⟨⟨a, b, h₁, h₂⟩, ⟨ha, h₃⟩, fun e h => Iso.ext (ext_of_isDominant i (h.1.trans ha.symm))⟩

end Liu1912.CurveScheme.FixedBase
