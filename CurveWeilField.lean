module

public import CurveWeilUniversal
public import CurveTensorScheme

/-! An actual finite surjective map of integral curves supplies the finite
extension and a single Weil presentation over the global function field. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveWeilBase
open AlgebraicGeometry CategoryTheory CurveScheme CurveTensor
open scoped TensorProduct

variable {X Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z]
  (l : Z ⟶ X) [AlgebraicGeometry.IsFinite l] [AlgebraicGeometry.Surjective l]

theorem finite_generic :
    letI := (genericPull l).toAlgebra
    Module.Finite X.functionField Z.functionField := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⊤) (x := genericPoint X) (by simp)
  have : Nonempty U := ⟨⟨genericPoint X, hx⟩⟩
  let _ := (genericPull l).toAlgebra
  let _ := (l.app U).hom.toAlgebra
  have := finite_sections l hU
  let e := (sectionsEquiv l hU X.functionField).trans
    (Algebra.TensorProduct.lid X.functionField Z.functionField)
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem exists_global :
    letI := (genericPull l).toAlgebra
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra X.functionField R),
      Nonempty (Model X.functionField R Z.functionField) := by
  let _ := (genericPull l).toAlgebra
  have := finite_generic l
  exact exists_weil (K := X.functionField) Z.functionField

end Liu1912.CurveWeilBase
