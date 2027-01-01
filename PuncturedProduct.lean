module

public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.Pi

/-! Pass from the completed finite algebra to its product of local fields. -/

@[expose] public section
noncomputable section
namespace Liu1912.Punctured
open TensorProduct
open scoped nonZeroDivisors

variable (O K : Type) [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]

section
variable (S F : Type) [CommRing S] [Field F] [Algebra O S] [Algebra S F]
  [Algebra O F] [Algebra K F] [IsScalarTower O K F] [IsScalarTower O S F]
  [IsIntegralClosure S O F] [Algebra.IsAlgebraic K F]

def localize : (K ⊗[O] S) ≃ₐ[K] F := by
  let _ := Algebra.TensorProduct.rightAlgebra (R := O) (A := K) (B := S)
  let _ := IsIntegralClosure.isLocalization O K F S
  let e := IsLocalization.algEquiv (Algebra.algebraMapSubmonoid S O⁰) (K ⊗[O] S) F
  refine AlgEquiv.ofRingEquiv (f := e.toRingEquiv) ?_
  suffices e.toRingEquiv.toRingHom.comp (algebraMap K (K ⊗[O] S)) = algebraMap K F from
    fun t => DFunLike.congr_fun this t
  apply IsLocalization.ringHom_ext O⁰
  ext a
  change e ((algebraMap O K a) ⊗ₜ[O] (1 : S)) = algebraMap K F (algebraMap O K a)
  rw [Algebra.TensorProduct.tmul_one_eq_one_tmul, ← IsScalarTower.algebraMap_apply]
  exact (e.commutes (algebraMap O S a)).trans (IsScalarTower.algebraMap_apply O S F a).symm

theorem localize_one (x : S) :
    localize O K S F (1 ⊗ₜ[O] x) = algebraMap S F x := by
  let _ := Algebra.TensorProduct.rightAlgebra (R := O) (A := K) (B := S)
  let _ := IsIntegralClosure.isLocalization O K F S
  exact (IsLocalization.algEquiv (Algebra.algebraMapSubmonoid S O⁰) (K ⊗[O] S) F).commutes x

end

variable {A D Y : Type} [CommRing A] [CommRing D] [Algebra A D] [Algebra A O]
  [Algebra A K] [IsScalarTower A O K] [Finite Y]
  {S : Y → Type} [∀ y, CommRing (S y)] [∀ y, Algebra O (S y)]
  (e : (O ⊗[A] D) ≃ₐ[O] (∀ y, S y))
  (F : Y → Type) [∀ y, Field (F y)]
  [∀ y, Algebra (S y) (F y)] [∀ y, Algebra O (F y)]
  [∀ y, Algebra K (F y)] [∀ y, IsScalarTower O K (F y)] [∀ y, IsScalarTower O (S y) (F y)]
  [∀ y, IsIntegralClosure (S y) O (F y)] [∀ y, Algebra.IsAlgebraic K (F y)]

def product (e : (O ⊗[A] D) ≃ₐ[O] (∀ y, S y)) :
    (K ⊗[A] D) ≃ₐ[K] (∀ y, F y) := by
  classical
  let _ := Fintype.ofFinite Y
  exact (Algebra.TensorProduct.cancelBaseChange A O K K D).symm.trans <|
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := K) (A₁ := K)) e).trans <|
    (Algebra.TensorProduct.piRight O K K S).trans <|
    AlgEquiv.piCongrRight (fun y => localize O K (S y) (F y))

theorem product_one (x : D) (y : Y) :
    product O K F e (1 ⊗ₜ[A] x) y = algebraMap (S y) (F y) (e (1 ⊗ₜ[A] x) y) := by
  exact localize_one O K (S y) (F y) _

end Liu1912.Punctured
