module

public import CurveHitAtlasEquiv

/-! The associated bundle is described by equivariant functions before tensoring
by the canonical power. The comparison is the tensor map on all linear tests. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Hit
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct KaehlerDifferential
open DifferentialAtlas

section
variable {A B M V Δ : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra ℂ B]
    [AddCommGroup M] [Module A M] [AddCommGroup V] [Module ℂ V] [Group Δ]
    (δ : Δ →* (V ≃ₗ[ℂ] V)) (τ : Δ → B →ₐ[ℂ] B)
    (base : ∀ g a, τ g (algebraMap A B a) = algebraMap A B a)

include base in
def equivCoeff : Submodule A (Module.Dual ℂ V →ₗ[ℂ] B) where
  carrier := {x | ∀ g l, τ g (x l) = x (l.comp (δ g).toLinearMap)}
  zero_mem' g l := map_zero (τ g)
  add_mem' {x y} hx hy g l := by
    rw [LinearMap.add_apply, map_add, hx, hy, LinearMap.add_apply]
  smul_mem' a x hx g l := by
    rw [LinearMap.smul_apply, Algebra.smul_def, map_mul, base, hx,
      LinearMap.smul_apply, Algebra.smul_def]

variable {δ τ base}

def evaluate (l : Module.Dual ℂ V) : equivCoeff δ τ base →ₗ[A] B where
  toFun x := x.val l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tests (u : M ⊗[A] equivCoeff δ τ base) : Module.Dual ℂ V →ₗ[ℂ] B ⊗[A] M where
  toFun l := (evaluate l).rTensor M (TensorProduct.comm A M _ u)
  map_add' l k := by
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, add_add_add_comm]
    | tmul m x =>
      simp only [TensorProduct.comm_tmul, LinearMap.rTensor_tmul]
      exact congrArg (fun b => b ⊗ₜ[A] m) (x.val.map_add l k) |>.trans (add_tmul _ _ _)
  map_smul' z l := by
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | tmul m x =>
      simp only [TensorProduct.comm_tmul, LinearMap.rTensor_tmul, RingHom.id_apply]
      exact congrArg (fun b => b ⊗ₜ[A] m) (x.val.map_smul z l) |>.trans (smul_tmul' _ _ _)

theorem tests_tmul (m : M) (x : equivCoeff δ τ base) (l : Module.Dual ℂ V) :
    tests (m ⊗ₜ[A] x) l = x.val l ⊗ₜ[A] m := by
  simp only [tests, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.comm_tmul,
    LinearMap.rTensor_tmul]
  rfl

theorem tests_add (u w : M ⊗[A] equivCoeff δ τ base) (l : Module.Dual ℂ V) :
    tests (u + w) l = tests u l + tests w l := by
  simp only [tests, LinearMap.coe_mk, AddHom.coe_mk, map_add]

def frameTensor (e : A ≃ₗ[A] M) (N : Type) [AddCommGroup N] [Module A N] :
    N ≃ₗ[A] M ⊗[A] N :=
  (TensorProduct.lid A N).symm.trans (e.rTensor N)

theorem frameTensor_apply (e : A ≃ₗ[A] M) {N : Type} [AddCommGroup N] [Module A N]
    (x : N) : frameTensor e N x = e 1 ⊗ₜ[A] x := by
  rw [frameTensor, LinearEquiv.trans_apply, TensorProduct.lid_symm_apply,
    LinearEquiv.rTensor_tmul]

end

end Liu1912.Cartan.Based.Hit
