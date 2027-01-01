module

public import TargetLocal
public import TargetCurve

/-! Identify the stabilizer quotient at a branch point. Its source is
defined using the base field K alone. Its target records the order on L. -/

@[expose] public section
noncomputable section
namespace Liu1912.Target
open Coalgebra Quadratic Branch
open scoped TensorProduct
attribute [local instance 80] groupOver
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {Ω : Type} [Field Ω] [Algebra L Ω] [Algebra K Ω]
  [@IsScalarTower K L Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul]
  (W : ValuationSubring Ω) (hW : Dominates W)
  {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} {b : Branch T}

section
variable {A : Type} [CommRing A] [HopfAlgebra K A] [IsCocomm K A]
  (e : AddMonoidAlgebra L (characters T) ≃ₐc[L] Split A)
  (action : ∀ χ, tau A (e (mon _ χ)) = e (mon _ (b.act χ)))

omit [IsCocomm K A] in
theorem direct_ramified : directUnits W K A = ramifiedUnits W A :=
  SetLike.ext fun p => (ramified_direct W p).symm

def descendQ : (Points K A ⧸ directUnits W K A) ≃+ b.Q disc :=
  (QuotientAddGroup.quotientAddEquivOfEq (direct_ramified W)).trans (ramifiedQ W hW e action)

theorem descendQ_mk (p : Points K A) :
    descendQ W hW e action (QuotientAddGroup.mk' (directUnits W K A) p) =
      b.reduce disc ((ramified e action).identify p) := rfl

theorem branch_read (p : Points K A) (χ : characters T) :
    (((ramified e action).identify p).val χ).toMul.val =
      Quadratic.extend (points K A p) (e (mon _ χ)) := rfl

end

namespace Centralizer
variable {F G A V : Type} [Field F] [CommRing G] [HopfAlgebra F G]
  [CommRing A] [HopfAlgebra F A] [IsCocomm F A] [AddCommGroup V] [Module F V]
  (C : Centralizer F G A V) [Algebra F K]
  (e : AddMonoidAlgebra L (characters T) ≃ₐc[L] Split (K ⊗[F] A))
  (action : ∀ χ, tau (K ⊗[F] A) (e (mon _ χ)) = e (mon _ (b.act χ)))

def ramifiedAt : C.Q K W ≃+ b.Q disc :=
  (C.compare K W).trans (descendQ W hW (A := K ⊗[F] A) e action)

theorem ramified_class (p : C.Local K) :
    ramifiedAt W hW C e action (C.classOf K W p) =
      b.reduce disc ((ramified e action).identify (C.rational K p)) := by
  unfold ramifiedAt
  rw [AddEquiv.trans_apply, compare_class]
  exact descendQ_mk W hW e action _

end Centralizer
end Liu1912.Target
