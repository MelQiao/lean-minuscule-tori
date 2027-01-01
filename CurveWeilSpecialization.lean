module

public import CurveWeilEvaluation
public import CurveWeilNegative

/-! The ramified coordinate on an arbitrary test algebra over the
splitting field. The test algebra need not be reduced. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveWeilBase
open Quadratic CurveGlobal
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring

variable {F E R : Type} [CommRing F] [CommRing E] [CommRing R]
  [Algebra F E] [Algebra F R] (W : Model F R E) [Algebra F K]
  [Algebra F L] [IsScalarTower F K L]
  (σ : K ⊗[F] E →ₐ[K] L)
  (D : Type) [CommRing D] [Algebra L D] [Algebra F D] [IsScalarTower F L D] (q : R →ₐ[F] D)

theorem Model.ramified_specialization :
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom F L D) q (fun _ _ => Commute.all _ _)
      (Algebra.TensorProduct.cancelBaseChange F K L L R (W.ramified.coordinate σ).val) =
    Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom F L D).comp
      ((AlgHom.liftEquiv F K E L).symm σ)) (AlgHom.id F D)
        (fun _ _ => Commute.all _ _) (push F q W.universal).val := by
  rw [W.ramified_coordinate]
  change _ = Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom F L D).comp
    ((AlgHom.liftEquiv F K E L).symm σ)) (AlgHom.id F D)
      (fun _ _ => Commute.all _ _) (change F E q W.universal.val)
  generalize W.universal.val = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a x =>
    rw [change, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    rfl

end Liu1912.CurveWeilBase
