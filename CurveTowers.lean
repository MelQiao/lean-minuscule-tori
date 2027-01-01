module

public import CurvePullback
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.AdicCompletion.Noetherian

/-! Derive local fraction field and integral closure data from completed discs. -/

@[expose] public section
noncomputable section
namespace Liu1912.Curve
open Quadratic PowerSeries CompletedFibre LocalFactors

theorem disc_injective (f : O →+* O) (hx : f X ≠ 0) : Function.Injective f := by
  suffices ∀ x : O, x ≠ 0 → f x ≠ 0 from fun x y h =>
    sub_eq_zero.mp (Classical.byContradiction fun he => this _ he (by rw [map_sub, h, sub_self]))
  intro x h
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h irreducible_X
  rw [map_mul, map_pow]
  exact mul_ne_zero (u.isUnit.map f).ne_zero (pow_ne_zero n hx)

variable {A D : Type} [CommRing A] [CommRing D] [IsDedekindDomain A] [IsDedekindDomain D]
  [Algebra A D] [Module.Finite A D] [Module.IsTorsionFree A D]
  (p : Ideal A) [p.IsMaximal] (hp : p ≠ 0) (y : p.primesOver D)

theorem base_injective (d : AdicCompletion p A ≃+* O) (dy : AdicCompletion y.val D ≃+* O) :
    Function.Injective (baseMap p D hp y) := by
  have hx : onCharts p hp y d dy X ≠ 0 := by
    intro h
    have e := onCharts_span p hp y d dy
    rw [h, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton] at e
    exact (pow_ne_zero _ (X_ne_zero (R := ℂ))) (e.symm.eq_zero_iff.mpr rfl)
  intro a b h
  apply d.injective
  apply disc_injective _ hx
  change dy (baseMap p D hp y (d.symm (d a))) = dy (baseMap p D hp y (d.symm (d b)))
  rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, h]

attribute [local instance] CompletedFibre.fibreAlgebra
variable [Fact (p ≠ 0)]

theorem component_finite : Module.Finite (AdicCompletion p A) (AdicCompletion y.val D) := by
  let f := (Pi.evalAlgHom (AdicCompletion p A)
    (fun z : p.primesOver D => AdicCompletion z.val D) y).comp
      (completedAlgebra p D (Fact.out : p ≠ 0)).toAlgHom
  exact Module.Finite.of_surjective f.toLinearMap
    ((Function.surjective_eval y).comp (completedAlgebra p D (Fact.out : p ≠ 0)).surjective)

/-- Keep the field and its actual two scalar maps together. -/
structure LocalField (R S M : Type) [CommRing R] [CommRing S] [Field M]
    [Algebra R S] [Algebra R M] where
  F : Type
  [field : Field F]
  [fromDisc : Algebra S F]
  [fromBase : Algebra R F]
  [fromGeneric : Algebra M F]
  [fraction : IsFractionRing S F]
  [discTower : IsScalarTower R S F]
  [genericTower : IsScalarTower R M F]
  [normal : IsIntegralClosure S R F]
  [algebraic : Algebra.IsAlgebraic M F]

attribute [local instance] LocalField.field LocalField.fromDisc LocalField.fromBase
  LocalField.fromGeneric LocalField.fraction LocalField.discTower LocalField.genericTower
  LocalField.normal LocalField.algebraic

def localField {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    (M : Type) [Field M] [Algebra R M] [IsFractionRing R M] (e : S ≃+* O)
    (hf : Function.Injective (algebraMap R S)) : LocalField R S M := by
  let _ := e.injective.isDomain e.toRingHom
  let _ : IsIntegrallyClosed S := IsIntegrallyClosed.of_equiv e.symm
  let E := FractionRing S
  have inj : Function.Injective (algebraMap R E) := by
    rw [IsScalarTower.algebraMap_eq R S E]
    exact (IsFractionRing.injective S E).comp hf
  letI : Algebra M E := (IsFractionRing.lift (K := M) inj).toAlgebra
  let _ : IsScalarTower R M E := IsScalarTower.of_algebraMap_eq (R := R) (S := M) (A := E) fun a =>
    (IsFractionRing.lift_algebraMap inj a).symm
  let _ := IsIntegralClosure.of_isIntegrallyClosed S R E
  let _ := isAlgebraic_of_isFractionRing R S M E
  exact { F := E }

def fibres (M : Type) [Field M] [Algebra (AdicCompletion p A) M]
    [IsFractionRing (AdicCompletion p A) M]
    (d : AdicCompletion p A ≃+* O) (dy : AdicCompletion y.val D ≃+* O) :
    LocalField (AdicCompletion p A) (AdicCompletion y.val D) M := by
  let _ := component_finite p y
  exact localField M dy (base_injective p (Fact.out : p ≠ 0) y d dy)

end Liu1912.Curve
