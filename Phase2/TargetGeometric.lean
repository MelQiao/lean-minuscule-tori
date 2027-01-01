module

public import TargetBaseChange
public import TargetQuotient
public import CurveCameralDescent

/-! Direct and iterated extension give the same geometric character
test. The ramified tower uses a common algebraic closure. -/

@[expose] public section
noncomputable section
namespace Liu1912.Target
open Coalgebra Bialgebra Quadratic
open scoped TensorProduct
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra F E]
  [Algebra F Ω] [Algebra E Ω] [IsScalarTower F E Ω]
  {A : Type} [CommRing A] [Bialgebra F A]

theorem extend_twice (p : A →ₐ[F] F) (z : Ω ⊗[F] A) :
    extendPoint Ω (extendPoint E p) (nest F E Ω A z) = extendPoint Ω p z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul l a =>
    rw [nest_pure, extendPoint_pure, extendPoint_pure, one_mul, extendPoint_pure,
      ← IsScalarTower.algebraMap_apply]

theorem unitTest_extend (V : ValuationSubring Ω) (p : A →ₐ[F] F) :
    unitTest V p ↔ unitTest V (A := E ⊗[F] A) (extendPoint E p) := by
  let n := nest F E Ω A
  constructor
  · intro h χ
    have hx := h (n.symm.toBialgHom.comp χ)
    change V.valuation (extendPoint Ω p (n.symm (χ (.single 1 1)))) = 1 at hx
    rw [← extend_twice (E := E), show nest F E Ω A = n from rfl, n.apply_symm_apply] at hx
    exact hx
  · intro h χ
    have hx := h (n.toBialgHom.comp χ)
    change V.valuation (extendPoint Ω (extendPoint E p) (nest F E Ω A (χ (.single 1 1)))) = 1 at hx
    rwa [extend_twice] at hx

section
variable [Algebra L Ω] [Algebra K Ω] [@IsScalarTower K L Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul]
  (V : ValuationSubring Ω)
  {B : Type} [CommRing B] [HopfAlgebra K B]

theorem ramified_direct (p : Points K B) :
    p ∈ ramifiedUnits V B ↔ unitTest V (points K B p) := by
  have h := unitTest_extend (E := L) V (points K B p)
  exact (ramified_condition V p).trans h.symm

end

attribute [local instance 2300] DivisionSemiring.to_moduleIsTorsionFree in
theorem common_closure :
    letI := CurveScheme.closure_instance
    IsAlgClosure K (AlgebraicClosure L) := by
  have := CurveScheme.closure_instance
  exact (CurveScheme.closure_tower (Ω := AlgebraicClosure L)).2

end Liu1912.Target
