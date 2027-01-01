module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.PiTensorProduct

/-! Tensor powers in rank one, with arbitrary coefficient rings.
Testing a finite dimensional vector by all linear forms loses no data. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Hit
open TensorProduct

section
variable (A : Type) [CommRing A] {D : Type} [AddCommGroup D] [Module A D]

def purePower (n : ℕ) (v : D) : TensorPower A n D :=
  PiTensorProduct.tprod A (fun _ : Fin n => v)

theorem purePower_smul (n : ℕ) (u : A) (v : D) :
    purePower A n (u • v) = u ^ n • purePower A n v := by
  simpa only [purePower, RingHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    using (PiTensorProduct.tprod A (s := fun _ : Fin n => D)).map_smul_univ
      (fun _ => u) (fun _ => v)
end

section
variable {A D : Type} [CommRing A] [AddCommGroup D] [Module A D]
    (B : Type) [CommRing B] [Algebra A B] (n : ℕ) (e : A ≃ₗ[A] D)

def powerFrame : A ≃ₗ[A] TensorPower A n D :=
  (PiTensorProduct.constantBaseRingEquiv (Fin n) A).toLinearEquiv.symm.trans
    (PiTensorProduct.congr (fun _ => e))

theorem powerFrame_one : powerFrame n e 1 = purePower A n (e 1) := by
  have h : (PiTensorProduct.constantBaseRingEquiv (Fin n) A).toLinearEquiv.symm 1 =
      PiTensorProduct.tprod A (fun _ : Fin n => (1 : A)) := by
    rw [LinearEquiv.symm_apply_eq]
    change 1 = PiTensorProduct.constantBaseRingEquiv (Fin n) A _
    rw [PiTensorProduct.constantBaseRingEquiv_tprod, Finset.prod_const_one]
  rw [powerFrame, LinearEquiv.trans_apply, h, PiTensorProduct.congr_tprod]
  rfl

def pullFrame : B ≃ₗ[B] B ⊗[A] TensorPower A n D :=
  (AlgebraTensorModule.rid A B B).symm.trans ((powerFrame n e).baseChange A B A _)

theorem pullFrame_apply (b : B) :
    pullFrame B n e b = b ⊗ₜ[A] purePower A n (e 1) := by
  rw [pullFrame, LinearEquiv.trans_apply, AlgebraTensorModule.rid_symm_apply,
    LinearEquiv.baseChange_tmul, powerFrame_one]

variable {B}

theorem transition_iff {w : D} {u : A} (hw : w = u • e 1) (a b : B) :
    a ⊗ₜ[A] purePower A n w = b ⊗ₜ[A] purePower A n (e 1) ↔
      b = algebraMap A B u ^ n * a := by
  rw [hw, purePower_smul, ← smul_tmul, Algebra.smul_def, map_pow,
    ← pullFrame_apply, ← pullFrame_apply, (pullFrame B n e).injective.eq_iff, eq_comm]

end

section
variable (V B : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup B] [Module ℂ B]

def test : V ⊗[ℂ] B ≃ₗ[ℂ] (Module.Dual ℂ V →ₗ[ℂ] B) :=
  (TensorProduct.congr (Module.evalEquiv ℂ V) (LinearEquiv.refl ℂ B)).trans
    (dualTensorHomEquiv ℂ (Module.Dual ℂ V) B)

variable {V B} {C : Type} [AddCommGroup C] [Module ℂ C]

theorem test_tmul (v : V) (b : B) (l : Module.Dual ℂ V) :
    test V B (v ⊗ₜ[ℂ] b) l = l v • b := by
  rw [test, LinearEquiv.trans_apply, TensorProduct.congr_tmul, dualTensorHomEquiv_tmul]
  rfl

theorem test_map (f : B →ₗ[ℂ] C) (t : V ⊗[ℂ] B) (l : Module.Dual ℂ V) :
    test V C (f.lTensor V t) l = f (test V B t l) := by
  induction t using TensorProduct.inductionOn with
  | tmul v b => rw [LinearMap.lTensor_tmul, test_tmul, test_tmul, map_smul]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

theorem test_move (g : V →ₗ[ℂ] V) (t : V ⊗[ℂ] B) (l : Module.Dual ℂ V) :
    test V B (g.rTensor B t) l = test V B t (l.comp g) := by
  induction t using TensorProduct.inductionOn with
  | tmul v b => rw [LinearMap.rTensor_tmul, test_tmul, test_tmul, LinearMap.comp_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

theorem equivariance_iff (g : V →ₗ[ℂ] V) (f : B →ₗ[ℂ] B) (t : V ⊗[ℂ] B) :
    f.lTensor V t = g.rTensor B t ↔ ∀ l, f (test V B t l) = test V B t (l.comp g) := by
  rw [← (test V B).injective.eq_iff, LinearMap.ext_iff]
  simp only [test_map, test_move]

end

end Liu1912.Cartan.Based.Hit
