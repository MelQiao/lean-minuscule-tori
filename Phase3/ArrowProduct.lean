module

public import TargetGeneric
public import TargetPoints

/-! Evaluate actual cocharacters on units of an arbitrary test algebra.
Products of points use the group law of the target Hopf algebra. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open Target Coalgebra Bialgebra WithConv
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {F H A D R M : Type} [Field F] [Field H] [Algebra F H]
  [CommRing A] [Bialgebra F A] [CommRing D] [Algebra F D]
  [CommRing R] [Algebra F R] [AddCommGroup M]

def pushPoint (p : D →ₐ[F] R) : WithConv (A →ₐ[F] D) →* WithConv (A →ₐ[F] R) where
  toFun x := toConv (p.comp x.ofConv)
  map_one' := by
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    change p ((1 : WithConv (A →ₐ[F] D)).ofConv a) = _
    rw [AlgHom.convOne_apply, AlgHom.convOne_apply, p.commutes]
  map_mul' x y := WithConv.ext (AlgHom.comp_convMul_distrib p x y)

variable [Algebra H D] [IsScalarTower F H D]
  (e : AddMonoidAlgebra H M ≃ₐc[H] H ⊗[F] A)

def reading (x : M) : WithConv (A →ₐ[F] D) →* D where
  toFun p := AlgHom.liftEquiv F H A D p.ofConv (e (.single x 1))
  map_one' := by
    have eq : AlgHom.liftEquiv F H A D (1 : WithConv (A →ₐ[F] D)).ofConv =
        (1 : WithConv (H ⊗[F] A →ₐ[H] D)).ofConv := by
      apply (AlgHom.liftEquiv F H A D).symm.injective
      rw [Equiv.symm_apply_apply]
      apply AlgHom.ext
      intro a
      rw [AlgHom.liftEquiv_symm_apply, AlgHom.convOne_apply, AlgHom.convOne_apply,
        TensorProduct.counit_tmul, counit_one, Algebra.smul_def, mul_one,
        ← IsScalarTower.algebraMap_apply]
    rw [eq, AlgHom.convOne_apply,
      ((AddMonoidAlgebra.isGroupLikeElem_single_one (R := H) (A := H) x).map e).counit_eq_one,
      map_one]
  map_mul' p q := by
    let l := AlgHom.liftEquiv F H A D
    have eq : l (p * q).ofConv =
        (toConv (l p.ofConv) * toConv (l q.ofConv)).ofConv := by
      apply l.symm.injective
      rw [Equiv.symm_apply_apply]
      apply AlgHom.ext
      intro a
      dsimp only [l]
      rw [AlgHom.convMul_apply, AlgHom.liftEquiv_symm_apply,
        AlgHom.convMul_apply, TensorProduct.comul_tmul, comul_one,
        ← (Coalgebra.Repr.arbitrary F a).eq]
      simp only [TensorProduct.tmul_sum, map_sum, Algebra.TensorProduct.one_def,
        TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
        Algebra.TensorProduct.lift_tmul, AlgHom.liftEquiv_tmul, one_smul]
    change l (p * q).ofConv (e (.single x 1)) = _
    rw [eq, AlgHom.convMul_apply,
      ((AddMonoidAlgebra.isGroupLikeElem_single_one (R := H) (A := H) x).map e).comul_eq_tmul_self,
      Algebra.TensorProduct.lift_tmul]

theorem readings_ext (p q : WithConv (A →ₐ[F] D))
    (h : ∀ x, reading e x p = reading e x q) : p = q := by
  apply WithConv.ext
  apply (AlgHom.liftEquiv F H A D).injective
  have he : (AlgHom.liftEquiv F H A D p.ofConv).comp e.toAlgEquiv.toAlgHom =
      (AlgHom.liftEquiv F H A D q.ofConv).comp e.toAlgEquiv.toAlgHom := by
    apply (AddMonoidAlgebra.lift H D M).symm.injective
    exact MonoidHom.ext fun x => h x.toAdd
  apply AlgHom.ext
  intro a
  obtain ⟨w, rfl⟩ := e.surjective a
  exact DFunLike.congr_fun he w

def evaluateUnit (H : Type) [Field H] [Algebra H D] (z : Dˣ) :
    AddMonoidAlgebra H ℤ →ₐ[H] D :=
  (AddMonoidAlgebra.lift H D ℤ) {
    toFun := fun m => (z ^ m.toAdd).val
    map_one' := by change (z ^ (0 : ℤ)).val = 1; rw [zpow_zero]; rfl
    map_mul' := by
      intro x y
      change (z ^ (x.toAdd + y.toAdd)).val = _
      rw [zpow_add]
      rfl }

theorem evaluate_axis (z : Dˣ) (m : ℤ) :
    evaluateUnit H z (.single m 1) = (z ^ m).val := by
  change evaluateUnit H z (AddMonoidAlgebra.of H ℤ (Multiplicative.ofAdd m)) = _
  rw [evaluateUnit, AddMonoidAlgebra.lift_of]
  rfl

def onePoint (f : M →+ ℤ) (z : Dˣ) : WithConv (A →ₐ[F] D) :=
  toConv ((AlgHom.liftEquiv F H A D).symm
    ((evaluateUnit H z).comp ((AddMonoidAlgebra.mapDomainBialgHom H f).toAlgHom.comp
      e.symm.toAlgEquiv.toAlgHom)))

theorem onePoint_apply (f : M →+ ℤ) (z : Dˣ) (a : A) :
    (onePoint e f z).ofConv a = evaluateUnit H z (atLabel e f a) := rfl

theorem read_onePoint (f : M →+ ℤ) (z : Dˣ) (x : M) :
    reading e x (onePoint e f z) = (z ^ f x).val := by
  change AlgHom.liftEquiv F H A D ((AlgHom.liftEquiv F H A D).symm _) (e (.single x 1)) = _
  rw [Equiv.apply_symm_apply, AlgHom.comp_apply, AlgHom.comp_apply]
  change evaluateUnit H z (AddMonoidAlgebra.mapDomainBialgHom H f
    (e.symm (e (.single x 1)))) = _
  rw [e.symm_apply_apply, AddMonoidAlgebra.mapDomainBialgHom_single, evaluate_axis]

end Liu1912.Arrow
