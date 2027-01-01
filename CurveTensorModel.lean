module

public import CurveTensorChart
public import CurveModel

/-! The existing local factors of the affine generic algebra also give
the factors of the tensor product of function fields. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveTensor
open AlgebraicGeometry CategoryTheory CurveScheme CurveSpec Curve Fibre.Affine
open scoped TensorProduct

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  {U : X.Opens} [Nonempty U] {D : Type} [CommRing D] [Nontrivial D]
  [Algebra Γ(X, U) D] [Algebra ℂ D]
  (i : space D ⟶ Y) [IsOpenImmersion i]
  (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  (hU : IsAffineOpen U) (hi : i ≫ f = base Γ(X, U) D ≫ hU.fromSpec)
  {K : Type} [Field K] [Algebra Γ(X, U) K] [Algebra X.functionField K]
  [IsScalarTower Γ(X, U) X.functionField K]
  {p : Ideal Γ(X, U)} (M : Model p K D)

def modelEquiv :
    letI := (genericPull f).toAlgebra
    K ⊗[X.functionField] Y.functionField ≃ₐ[K] (∀ y, M.F y) :=
  (chartEquiv i f hU hi K).symm.trans M.e

theorem modelEquiv_chart (d : D) (y : p.primesOver D) :
    letI := (genericPull f).toAlgebra
    modelEquiv i f hU hi M ((1 : K) ⊗ₜ[X.functionField] chartPull i d) y =
      algebraMap (discAt y) (M.F y) (algebraMap D (discAt y) d) := by
  let _ := (genericPull f).toAlgebra
  rw [modelEquiv, AlgEquiv.trans_apply, ← chartEquiv_one_tmul i f hU hi K,
    AlgEquiv.symm_apply_apply]
  exact M.affine d y

end Liu1912.CurveTensor
