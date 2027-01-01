module

public import CurveDenseDimension
public import CurveExtendProper

/-! Liu v3, Construction 19.3(1). Starting with the open cover and a
compactification over the complex numbers, construct the model projection
without assuming a map on the compactification or its dimension. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {X Y V : Scheme.{0}}

/-- The target is proper of dimension at most one. The given morphism on
the dense open need only be locally quasi-finite. Both connectedness and
the dimension bound on the model follow from the dense open. -/
theorem model_projection (σ : Y ⟶ Spec (.of ℂ)) [Smooth σ] [IsProper σ]
    (π : X ⟶ Spec (.of ℂ)) [IsProper π] (hdim : topologicalKrullDim X ≤ 1)
    (p : V ⟶ X) [LocallyQuasiFinite p] [ConnectedSpace V]
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
    (hp : p ≫ π = i ≫ σ) :
    topologicalKrullDim Y ≤ 1 ∧ ∃! f : Y ⟶ X, i ≫ f = p ∧ f ≫ π = σ := by
  have : ConnectedSpace Y := by
    rw [connectedSpace_iff_univ, ← hi.closure_eq]
    exact (isConnected_range i.continuous).closure
  have := LocallyOfFiniteType.jacobsonSpace σ
  have := LocallyOfFiniteType.isLocallyNoetherian σ
  have hy := dimension_of_dense_open i hi (dimension_of_quasi_finite p hdim)
  exact ⟨hy, extend_dense_model σ π hy i hi p hp⟩

end Liu1912.CurveScheme
