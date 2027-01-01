module

public import TargetOrder
public import Unramified

/-! Rational points carry the convolution group law of the coordinate
Hopf algebra. The multiplicativity required by AffineTorus follows. -/

@[expose] public section
noncomputable section
namespace Liu1912.Target
open Coalgebra Bialgebra WithConv Quadratic Branch
open scoped TensorProduct
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

abbrev Points (D : Type) [Field D] (A : Type) [CommRing A] [Algebra D A] :=
  Additive (WithConv (A →ₐ[D] D))

def points (D : Type) [Field D] (A : Type) [CommRing A] [Algebra D A] :
    Points D A ≃ (A →ₐ[D] D) :=
  Additive.ofMul.symm.trans (WithConv.equiv _)

section
variable {D Ω A : Type} [Field D] [Field Ω] [Algebra D Ω] [CommRing A] [Bialgebra D A]

theorem extendPoint_pure (p : A →ₐ[D] D) (l : Ω) (a : A) :
    extendPoint Ω p (l ⊗ₜ[D] a) = l * algebraMap D Ω (p a) := rfl

theorem extendPoint_mul (p q : WithConv (A →ₐ[D] D)) :
    extendPoint Ω (p * q).ofConv =
      (toConv (extendPoint Ω p.ofConv) * toConv (extendPoint Ω q.ofConv)).ofConv := by
  apply (AlgHom.liftEquiv D Ω A Ω).symm.injective
  apply AlgHom.ext
  intro a
  change extendPoint Ω (p * q).ofConv ((1 : Ω) ⊗ₜ[D] a) =
    (toConv (extendPoint Ω p.ofConv) * toConv (extendPoint Ω q.ofConv)).ofConv ((1 : Ω) ⊗ₜ[D] a)
  rw [extendPoint_pure, one_mul, AlgHom.convMul_apply, AlgHom.convMul_apply,
    TensorProduct.comul_tmul, comul_one, ← (Coalgebra.Repr.arbitrary D a).eq]
  simp only [TensorProduct.tmul_sum, map_sum, Algebra.TensorProduct.one_def,
    TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
    Algebra.TensorProduct.lift_tmul, extendPoint_pure, one_mul, map_mul]

theorem groupLike_product (p q : WithConv (A →ₐ[D] D)) {a : A} (ha : IsGroupLikeElem D a) :
    (p * q).ofConv a = p.ofConv a * q.ofConv a := by
  rw [AlgHom.convMul_apply, ha.comul_eq_tmul_self, Algebra.TensorProduct.lift_tmul]

end

variable {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} {b : Branch T}

section
variable {A : Type} [CommRing A] [HopfAlgebra K A] [IsCocomm K A]
  (e : AddMonoidAlgebra L (characters T) ≃ₐc[L] Split A)
  (action : ∀ χ, tau A (e (mon _ χ)) = e (mon _ (b.act χ)))

def ramified : AffineTorus b A (Points K A) where
  chart := ⟨e.toAlgEquiv, action⟩
  points := points K A
  character p q χ := by
    change extendPoint L (p.toMul * q.toMul).ofConv (e (mon _ χ)) =
      extendPoint L p.toMul.ofConv (e (mon _ χ)) * extendPoint L q.toMul.ofConv (e (mon _ χ))
    rw [extendPoint_mul]
    exact groupLike_product _ _ ((AddMonoidAlgebra.isGroupLikeElem_single_one
      (R := L) (A := L) χ).map e)

end

section
variable {A M : Type} [CommRing A] [HopfAlgebra L A] [AddCommGroup M]
  (e : AddMonoidAlgebra L M ≃ₐc[L] A)

def read (p : A →ₐ[L] L) : M →+ U :=
  let g := (AddMonoidAlgebra.lift L L M).symm (p.comp e.toAlgEquiv.toAlgHom)
  AddMonoidHom.mk' (fun x => Additive.ofMul (g.toHomUnits (Multiplicative.ofAdd x)))
    (fun x y => Additive.ext (map_mul g.toHomUnits (Multiplicative.ofAdd x)
      (Multiplicative.ofAdd y)))

def writePoint (a : M →+ U) : A →ₐ[L] L :=
  let g : Multiplicative M →* L :=
    { toFun := fun x => (a x.toAdd).toMul.val
      map_one' := by
        change (a 0).toMul.val = 1
        rw [map_zero]
        rfl
      map_mul' := by
        intro x y
        change (a (x.toAdd + y.toAdd)).toMul.val = _
        rw [map_add]
        rfl }
  ((AddMonoidAlgebra.lift L L M) g).comp e.toAlgEquiv.symm.toAlgHom

theorem write_value (a : M →+ U) (x : M) :
    writePoint e a (e (mon M x)) = (a x).toMul.val := by
  change writePoint e a (e.toAlgEquiv (mon M x)) = _
  simp only [writePoint, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
    mon, AddMonoidAlgebra.lift_of]
  rfl

attribute [local instance 2000] AddCommGroup.toAddCommMonoid
  AddCommMonoid.toAddMonoid AddMonoid.toAddZeroClass

def ordinary : Points L A ≃+ (M →+ U) where
  toFun p := read e p.toMul.ofConv
  invFun a := Additive.ofMul (toConv (writePoint e a))
  right_inv a := AddMonoidHom.ext fun x => Additive.ext (Units.ext (write_value e a x))
  left_inv p := by
    apply (points L A).injective
    change writePoint e (read e p.toMul.ofConv) = p.toMul.ofConv
    have he : (writePoint e (read e p.toMul.ofConv)).comp e.toAlgEquiv.toAlgHom =
        p.toMul.ofConv.comp e.toAlgEquiv.toAlgHom := by
      apply (AddMonoidAlgebra.lift L L M).symm.injective
      exact MonoidHom.ext fun x => write_value e _ x.toAdd
    apply AlgHom.ext
    intro z
    obtain ⟨w, rfl⟩ := e.surjective z
    exact DFunLike.congr_fun he w
  map_add' p q := by
    refine AddMonoidHom.ext fun x => Additive.ext (Units.ext ?_)
    exact groupLike_product p.toMul q.toMul
      ((AddMonoidAlgebra.isGroupLikeElem_single_one (R := L) (A := L) x).map e)

theorem ordinary_value (p : Points L A) (x : M) :
    (ordinary e p x).toMul.val = points L A p (e (mon M x)) := rfl

end
end Liu1912.Target
