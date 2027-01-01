module

public import CurveCartanDisc
public import Mathlib.LinearAlgebra.Contraction

/-! In a trivialization of the line bundle, the actual Cartan tensor
is equivalent over every complex algebra to a point of Sym(M).
Its value at a linear root agrees with the perfect pairing. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open TensorProduct

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)
variable [Module.Finite ℂ M] (B : Type) [CommRing B] [Algebra ℂ B]

def cartanForm : N ⊗[ℂ] B ≃ₗ[ℂ] (M →ₗ[ℂ] B) :=
  (TensorProduct.congr P.flip.toPerfPair (LinearEquiv.refl ℂ B)).trans (dualTensorHomEquiv ℂ M B)

def cartanPoint : N ⊗[ℂ] B ≃ (Functions M →ₐ[ℂ] B) :=
  (cartanForm P B).toEquiv.trans SymmetricAlgebra.lift

theorem eval_form (z : N ⊗[ℂ] B) (v : M) :
    cartanPoint P B z (SymmetricAlgebra.ι ℂ M v) = cartanForm P B z v :=
  SymmetricAlgebra.lift_ι_apply _ _

theorem eval_root (y : N) (b : B) (a : R) :
    cartanPoint P B (y ⊗ₜ[ℂ] b) (linearRoot P a) = P.root' a y • b := by
  rw [linearRoot, eval_form, cartanForm, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    dualTensorHomEquiv_tmul]
  rfl

theorem eval_discriminant [Fintype R] (z : N ⊗[ℂ] B) :
    cartanPoint P B z (weylDisc P).val = ∏ a, cartanForm P B z (P.root a) := by
  change cartanPoint P B z (∏ a, linearRoot P a) = _
  simp only [map_prod, linearRoot, eval_form]

theorem point_natural {C : Type} [CommRing C] [Algebra ℂ C] (f : B →ₐ[ℂ] C)
    (z : N ⊗[ℂ] B) :
    cartanPoint P C ((f.toLinearMap.lTensor N) z) = f.comp (cartanPoint P B z) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro v
  change cartanPoint P C _ (SymmetricAlgebra.ι ℂ M v) = f (cartanPoint P B z (SymmetricAlgebra.ι ℂ M v))
  rw [eval_form, eval_form]
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul y b =>
    rw [LinearMap.lTensor_tmul, cartanForm, cartanForm, LinearEquiv.trans_apply,
      LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.congr_tmul,
      dualTensorHomEquiv_tmul, dualTensorHomEquiv_tmul, map_smul]
    rfl

end Liu1912.Cartan.Based
