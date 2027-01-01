module

public import LocalPoints
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-! Characters after extending an affine split torus to any further
field. They are actual maps to Gₘ, in the contravariant convention. -/

@[expose] public section
noncomputable section
namespace Liu1912.Target
open Coalgebra Bialgebra Quadratic
open scoped TensorProduct
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {D : Type} [Field D] {A : Type} [CommRing A] [Bialgebra D A]
  {M : Type} [AddCommGroup M] (Ω : Type) [Field Ω] [Algebra D Ω]
  (e : AddMonoidAlgebra D M ≃ₐc[D] A)

abbrev Character (D : Type) [Field D] (A : Type) [CommRing A] [Bialgebra D A] :=
  AddMonoidAlgebra D ℤ →ₐc[D] A

def power (x : M) : Character D A :=
  e.toBialgHom.comp (AddMonoidAlgebra.mapDomainBialgHom D (zmultiplesHom M x))

theorem power_generator (x : M) :
    power e x (.single 1 1) = e (.single x 1) := by
  change e (AddMonoidAlgebra.mapDomainBialgHom D (zmultiplesHom M x) (.single 1 1)) = _
  rw [AddMonoidAlgebra.mapDomainBialgHom_single]
  simp

theorem power_bijective : Function.Bijective (power e) := by
  constructor
  · intro x y h
    have he : e (.single x 1) = e (.single y 1) := by
      rw [← power_generator, ← power_generator, h]
    exact AddMonoidAlgebra.single_left_injective (one_ne_zero (α := D)) (e.injective he)
  · intro f
    obtain ⟨g, hg⟩ := AddMonoidAlgebra.mapDomainBialgHomEquiv.surjective (e.symm.toBialgHom.comp f)
    obtain ⟨x, rfl⟩ := (zmultiplesHom M).surjective g
    change AddMonoidAlgebra.mapDomainBialgHom D (zmultiplesHom M x) = _ at hg
    refine ⟨x, ?_⟩
    unfold power
    rw [hg]
    exact DFunLike.ext _ _ fun z => e.apply_symm_apply (f z)

def extendSplitAlg : AddMonoidAlgebra Ω M ≃ₐ[Ω] Ω ⊗[D] A :=
  (AddMonoidAlgebra.scalarTensorEquiv D (M := M) Ω).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := Ω) (A₁ := Ω)) e.toAlgEquiv)

theorem extendSplitAlg_single (x : M) :
    extendSplitAlg Ω e (.single x 1) = (1 : Ω) ⊗ₜ[D] e (.single x 1) := by
  rw [extendSplitAlg, AlgEquiv.trans_apply, AddMonoidAlgebra.scalarTensorEquiv_symm_single]
  rfl

theorem groupLike_extend {a : A} (ha : IsGroupLikeElem D a) :
    IsGroupLikeElem Ω ((1 : Ω) ⊗ₜ[D] a) where
  counit_eq_one := by rw [TensorProduct.counit_tmul, ha.counit_eq_one, one_smul, counit_one]
  comul_eq_tmul_self := by
    rw [TensorProduct.comul_tmul, ha.comul_eq_tmul_self, comul_one]
    rfl

def extendSplit : AddMonoidAlgebra Ω M ≃ₐc[Ω] Ω ⊗[D] A := by
  have h (x : M) : IsGroupLikeElem Ω (extendSplitAlg Ω e (.single x 1)) := by
    rw [extendSplitAlg_single]
    exact groupLike_extend Ω ((AddMonoidAlgebra.isGroupLikeElem_single_one (R := D) x).map e)
  refine BialgEquiv.ofAlgEquiv (extendSplitAlg Ω e) ?_ ?_
  · ext x
    exact (h x).counit_eq_one.trans
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := Ω) (A := Ω) x).counit_eq_one.symm
  · ext x
    change Algebra.TensorProduct.map _ _ (comul (R := Ω) (AddMonoidAlgebra.single x (1 : Ω))) =
      comul (R := Ω) (extendSplitAlg Ω e (.single x 1))
    rw [(h x).comul_eq_tmul_self,
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := Ω) (A := Ω) x).comul_eq_tmul_self]
    rfl

/-- Even over an algebraic closure, every geometric character is the
scalar extension of a unique monomial on the original split torus. -/
theorem all_characters (χ : Character Ω (Ω ⊗[D] A)) :
    ∃! x : M, χ = power (extendSplit Ω e) x := by
  obtain ⟨x, rfl⟩ := (power_bijective (extendSplit Ω e)).surjective χ
  exact ⟨x, rfl, fun y hy => (power_bijective (extendSplit Ω e)).injective hy.symm⟩

def extendPoint (p : A →ₐ[D] D) : Ω ⊗[D] A →ₐ[Ω] Ω :=
  (AlgHom.liftEquiv D Ω A Ω) ((Algebra.ofId D Ω).comp p)

theorem character_value (p : A →ₐ[D] D) (x : M) :
    extendPoint Ω p (power (extendSplit Ω e) x (.single 1 1)) =
      algebraMap D Ω (p (e (.single x 1))) := by
  rw [power_generator]
  change extendPoint Ω p (extendSplitAlg Ω e (.single x 1)) = _
  rw [extendSplitAlg_single]
  change 1 * algebraMap D Ω (p (e (.single x 1))) = _
  exact one_mul _

end Liu1912.Target
