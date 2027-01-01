module

public import CompletionCRT
public import CompletionTensor
public import PuncturedProduct
public import Mathlib.RingTheory.DedekindDomain.Factorization

/-! Complete along the fibre. These indices are for the map to the base. -/

@[expose] public section
noncomputable section
namespace Liu1912.CompletedFibre
open scoped TensorProduct
open CompletionCRT

variable {A : Type} [CommRing A] [IsDomain A] (p : Ideal A) [p.IsMaximal]
  (D : Type) [CommRing D] [IsDedekindDomain D] [Algebra A D] [Module.Finite A D]
  [Module.IsTorsionFree A D]

omit [IsDomain A] [IsDedekindDomain D] [Module.IsTorsionFree A D] in
theorem coprime :
    Pairwise (Function.onFun IsCoprime (fun y : p.primesOver D => y.val)) := by
  intro i j hij
  have hi : i.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal _ p
  have hj : j.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal _ p
  exact Ideal.isCoprime_of_isMaximal (Subtype.coe_ne_coe.mpr hij)

omit [p.IsMaximal] [Module.Finite A D] in
theorem exponent (hp : p ≠ 0) (y : p.primesOver D) : 0 < y.val.ramificationIdx A :=
  Ideal.ramificationIdx_pos_of_isDedekindDomain' y.val hp

theorem factorization (hp : p ≠ 0) :
    p.map (algebraMap A D) = ∏ y : p.primesOver D, y.val ^ y.val.ramificationIdx A := by
  rw [Ideal.map_algebraMap_eq_finsetProd_pow hp, ← Finset.prod_set_coe]

def decompose (hp : p ≠ 0) :
    AdicCompletion (p.map (algebraMap A D)) D ≃+* ∀ y : p.primesOver D, AdicCompletion y.val D :=
  equiv (coprime p D) (exponent p D hp) (factorization p D hp)

theorem decompose_apply (hp : p ≠ 0) (x : D) (y : p.primesOver D) :
    decompose p D hp (algebraMap D _ x) y = algebraMap D (AdicCompletion y.val D) x :=
  equiv_algebraMap (coprime p D) (exponent p D hp) (factorization p D hp) x y

variable [IsNoetherianRing A]

def completed (hp : p ≠ 0) :
    (AdicCompletion p A ⊗[A] D) ≃+* ∀ y : p.primesOver D, AdicCompletion y.val D :=
  (CompletionTensor.ringEquiv p D).trans (decompose p D hp)

theorem completed_one_tmul (hp : p ≠ 0) (x : D) (y : p.primesOver D) :
    completed p D hp (1 ⊗ₜ[A] x) y = algebraMap D (AdicCompletion y.val D) x := by
  rw [completed, RingEquiv.trans_apply, CompletionTensor.ringEquiv_one_tmul, decompose_apply]

def baseMap (hp : p ≠ 0) (y : p.primesOver D) :
    AdicCompletion p A →+* AdicCompletion y.val D :=
  (Pi.evalRingHom (fun i : p.primesOver D => AdicCompletion i.val D) y).comp
    ((completed p D hp).toRingHom.comp (algebraMap (AdicCompletion p A) _))

def completedAlgebra (hp : p ≠ 0) :
    letI : ∀ y : p.primesOver D, Algebra (AdicCompletion p A) (AdicCompletion y.val D) :=
      fun y => (baseMap p D hp y).toAlgebra
    (AdicCompletion p A ⊗[A] D) ≃ₐ[AdicCompletion p A] ∀ y : p.primesOver D,
      AdicCompletion y.val D := by
  letI : ∀ y : p.primesOver D, Algebra (AdicCompletion p A) (AdicCompletion y.val D) :=
    fun y => (baseMap p D hp y).toAlgebra
  exact AlgEquiv.ofRingEquiv (f := completed p D hp) (fun _ => funext fun _ => rfl)

theorem reduction (hp : p ≠ 0) (x : D) (y : p.primesOver D) :
    AdicCompletion.evalOneₐ y.val (completed p D hp (1 ⊗ₜ[A] x) y) = 0 ↔ x ∈ y.val := by
  rw [completed_one_tmul]
  exact Ideal.Quotient.eq_zero_iff_mem

variable [Fact (p ≠ 0)]
local instance fibreAlgebra (y : p.primesOver D) : Algebra (AdicCompletion p A) (AdicCompletion y.val D) :=
  (baseMap p D (Fact.out : p ≠ 0) y).toAlgebra

variable (K : Type) [IsDomain (AdicCompletion p A)] [Field K]
  [Algebra (AdicCompletion p A) K] [IsFractionRing (AdicCompletion p A) K]
  [Algebra A K] [IsScalarTower A (AdicCompletion p A) K] (F : p.primesOver D → Type) [∀ y, Field (F y)]
  [∀ y, Algebra (AdicCompletion y.val D) (F y)] [∀ y, Algebra (AdicCompletion p A) (F y)]
  [∀ y, Algebra K (F y)]
  [∀ y, IsScalarTower (AdicCompletion p A) K (F y)]
  [∀ y, IsScalarTower (AdicCompletion p A) (AdicCompletion y.val D) (F y)]
  [∀ y, IsIntegralClosure (AdicCompletion y.val D) (AdicCompletion p A) (F y)]
  [∀ y, Algebra.IsAlgebraic K (F y)]

def punctured : (K ⊗[A] D) ≃ₐ[K] (∀ y, F y) :=
  Punctured.product (AdicCompletion p A) K F (completedAlgebra p D (Fact.out : p ≠ 0))

theorem punctured_one (x : D) (y : p.primesOver D) :
    punctured p D K F (1 ⊗ₜ[A] x) y =
      algebraMap (AdicCompletion y.val D) (F y) (algebraMap D (AdicCompletion y.val D) x) := by
  rw [punctured, Punctured.product_one]
  exact congrArg (algebraMap (AdicCompletion y.val D) (F y)) (completed_one_tmul p D (Fact.out : p ≠ 0) x y)

/-- A residue test on the completed local ring suffices for the centre
condition on affine functions used by both branches. -/
theorem punctured_centre (y : p.primesOver D) (V : F y → Prop)
    (h : ∀ a : AdicCompletion y.val D,
      V (algebraMap _ (F y) a) ↔ AdicCompletion.evalOneₐ y.val a = 0) (x : D) :
    V (punctured p D K F (1 ⊗ₜ[A] x) y) ↔ x ∈ y.val := by
  rw [punctured_one, h]
  exact Ideal.Quotient.eq_zero_iff_mem

end Liu1912.CompletedFibre
