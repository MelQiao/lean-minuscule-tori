module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.IsGaloisGroup.Basic
public import Mathlib.RingTheory.LinearDisjoint

/-! Descent on an affine test algebra. Invariance is checked on the
coefficients of a tensor, with no finite-dimensionality assumption on S. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open scoped TensorProduct

variable {F H S A : Type} [Field F] [Field H] [Algebra F H]
  [CommRing S] [Algebra F S] [CommRing A] [Algebra F A]

theorem one_injective (F H S : Type) [Field F] [Field H] [Algebra F H]
    [CommRing S] [Algebra F S] :
    Function.Injective (fun x : S => (1 : H) ⊗ₜ[F] x) :=
  Algebra.TensorProduct.includeRight_injective (algebraMap F H).injective

theorem fixed_tensor (z : H ⊗[F] S)
    (fixed : ∀ v : H →ₐ[F] H, Algebra.TensorProduct.map v (AlgHom.id F S) z = z)
    (inv : ∀ a : H, (∀ v : H →ₐ[F] H, v a = a) → ∃ y : F, algebraMap F H y = a) :
    ∃ x : S, (1 : H) ⊗ₜ[F] x = z := by
  classical
  let b := Module.Free.chooseBasis F S
  let c := b.baseChange H
  have coeff (i) : ∃ y : F, algebraMap F H y = c.repr z i := by
    apply inv
    intro v
    have eq (a : H ⊗[F] S) :
        v (c.repr a i) = c.repr (Algebra.TensorProduct.map v (AlgHom.id F S) a) i := by
      induction a using TensorProduct.inductionOn with
      | add a d ha hd => simp only [map_add, Finsupp.add_apply, ha, hd]
      | tmul h s =>
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        simp only [c, Module.Basis.baseChange_repr_tmul, map_smul]
    rw [eq, fixed]
  choose y hy using coeff
  refine ⟨∑ i ∈ (c.repr z).support, y i • b i, ?_⟩
  conv_rhs => rw [← c.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hy, TensorProduct.tmul_smul, algebraMap_smul, show c i = _ from
    Module.Basis.baseChange_apply H b i]

theorem descend (a : A →ₐ[F] H ⊗[F] S)
    (fixed : ∀ (v : H →ₐ[F] H) x, Algebra.TensorProduct.map v (AlgHom.id F S) (a x) = a x)
    (inv : ∀ z : H, (∀ v : H →ₐ[F] H, v z = z) → ∃ y : F, algebraMap F H y = z) :
    ∃! μ : A →ₐ[F] S, ∀ x, (1 : H) ⊗ₜ[F] μ x = a x := by
  choose g hg using fun x => fixed_tensor (a x) (fun v => fixed v x) inv
  have inj := one_injective F H S
  let i : S →ₐ[F] H ⊗[F] S := Algebra.TensorProduct.includeRight
  have eq (x) : i (g x) = a x := hg x
  let μ : A →ₐ[F] S :=
    { toFun := g
      map_zero' := inj (show i (g 0) = i 0 by rw [eq, map_zero, map_zero])
      map_one' := inj (show i (g 1) = i 1 by rw [eq, map_one, map_one])
      map_mul' x y := inj (show i (g (x * y)) = i (g x * g y) by rw [eq, map_mul, map_mul, eq, eq])
      map_add' x y := inj (show i (g (x + y)) = i (g x + g y) by rw [eq, map_add, map_add, eq, eq])
      commutes' x := inj (show i (g _) = i _ by rw [eq, a.commutes, i.commutes]) }
  exact ⟨μ, hg, fun ν h => AlgHom.ext fun x => inj ((h x).trans (hg x).symm)⟩

end Liu1912.Arrow
