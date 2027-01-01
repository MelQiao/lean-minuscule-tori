module

public import CurveWeilBase
public import CurveGlobalSplit

/-! The comparison preserves the actual rational point and its individual
projection functions. No equality is tested only after taking valuations. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveWeilBase
open Quadratic CurveGlobal
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring

variable {F E R : Type} [CommRing F] [CommRing E] [CommRing R]
  [Algebra F E] [Algebra F R] (W : Model F R E)

section
variable [Algebra F K]

theorem rational_tensor (z : E ⊗[F] K) :
    Algebra.TensorProduct.rid K K (K ⊗[F] E) (tensor F K E K z) =
      Algebra.TensorProduct.comm F E K z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul a c =>
    rw [tensor_tmul, Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.comm_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem Model.ramified_points (p : K ⊗[F] R →ₐ[K] K) :
    W.ramified.points p = Units.mapEquiv (Algebra.TensorProduct.comm F E K).toMulEquiv
      (push F ((AlgHom.liftEquiv F K R K).symm p) W.universal) := by
  change Units.mapEquiv (Algebra.TensorProduct.rid K K (K ⊗[F] E)).toMulEquiv
    (push K p (W.extended K)) = _
  rw [Model.eval]
  exact Units.ext (rational_tensor _)

variable [Algebra F L] [IsScalarTower F K L]

theorem Model.ramified_coordinate (σ : K ⊗[F] E →ₐ[K] L) :
    Algebra.TensorProduct.cancelBaseChange F K L L R (W.ramified.coordinate σ).val =
      Algebra.TensorProduct.map ((AlgHom.liftEquiv F K E L).symm σ) (AlgHom.id F R)
        W.universal.val := by
  change Algebra.TensorProduct.cancelBaseChange F K L L R
    (Algebra.TensorProduct.map σ (AlgHom.id K (K ⊗[F] R))
      (tensor F K E (K ⊗[F] R) (change F E Algebra.TensorProduct.includeRight W.universal.val))) = _
  generalize W.universal.val = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, hx, hy]
  | tmul a x =>
    rw [change, Algebra.TensorProduct.map_tmul, tensor_tmul, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply,
      Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
    rfl

end

section
variable [Algebra F L] {n : ℕ} (σ : Fin n → L ⊗[F] E →ₐ[L] L)
  (D : Type) [CommRing D] [Algebra L D] [Algebra F D] [IsScalarTower F L D]

theorem ordinary_projection (j : Fin n) (z : E ⊗[F] D) :
    splitProjection σ D j (tensor F L E D z) =
      Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom F L D).comp
        ((AlgHom.liftEquiv F L E L).symm (σ j))) (AlgHom.id F D)
          (fun _ _ => Commute.all _ _) z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul a x =>
    rw [tensor_tmul, splitProjection_tmul, Algebra.TensorProduct.lift_tmul,
      Algebra.smul_def]
    rfl

theorem ordinary_bijective :
    letI : CommRing (L ⊗[F] E) := inferInstance
    letI : Algebra L (L ⊗[F] E) := inferInstance
    Function.Bijective (fun (a : ((L ⊗[F] E) ⊗[L] D)ˣ) (j : Fin n) =>
      Units.map (splitProjection σ D j).toRingHom.toMonoidHom a) →
    Function.Bijective (fun (a : (E ⊗[F] D)ˣ) (j : Fin n) =>
      Units.map (splitProjection σ D j).toRingHom.toMonoidHom (units F L E D a)) :=
  fun h => h.comp (units F L E D).bijective

end

end Liu1912.CurveWeilBase
