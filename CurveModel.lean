module

public import CurveBase
public import CurveParameter
public import CurveTowers
public import CurveWeil
public import CompletedSource
public import CurveQuotient

/-! The local fields over the actual primes of an affine curve. The affine
algebra is the one before completion; the map on 1 ⊗ f is part of the comparison. -/

@[expose] public section
noncomputable section
namespace Liu1912.Curve
open Quadratic CompletedFibre LocalFactors Fibre.Affine
open scoped TensorProduct

variable {A D : Type} [CommRing A] [CommRing D] [Algebra A D]
  (p : Ideal A) (M : Type) [Field M] [Algebra A M]

structure Model (p : Ideal A) (M : Type) [Field M] [Algebra A M]
    (D : Type) [CommRing D] [Algebra A D] [Algebra ℂ D] where
  F : p.primesOver D → Type
  [field : ∀ y, Field (F y)]
  [fromDisc : ∀ y, Algebra (discAt y) (F y)]
  [fraction : ∀ y, IsFractionRing (discAt y) (F y)]
  [generic : ∀ y, Algebra M (F y)]
  dy : ∀ y : p.primesOver D, discAt y ≃+* O
  constants : ∀ y : p.primesOver D, ComplexChart y.val (dy y)
  e : (M ⊗[A] D) ≃ₐ[M] (∀ y, F y)
  affine : ∀ (x : D) y, e (1 ⊗ₜ[A] x) y = algebraMap (discAt y) (F y) (algebraMap D (discAt y) x)

attribute [instance] Model.field Model.fromDisc Model.fraction Model.generic

variable [Algebra ℂ D] {p M}

def Model.v (U : Model p M D) (y : p.primesOver D) : Order (U.F y) :=
  CompletedOrder.normalized (U.F y) (U.dy y)

def Model.units (U : Model p M D) : (M ⊗[A] D)ˣ ≃* (∀ y, U.F y)ˣ :=
  Units.mapEquiv U.e.toMulEquiv

def Model.regular (U : Model p M D) (r : ∀ y : p.primesOver D, discAt y) :
    ∀ y, U.F y := fun y => algebraMap (discAt y) (U.F y) (r y)

theorem Model.realize (U : Model p M D) (r : ∀ y : p.primesOver D, discAt y)
    (hr : ∀ y, r y ≠ 0) : ∃ a : (M ⊗[A] D)ˣ, (U.units a).val = U.regular r := by
  let x (y : p.primesOver D) : (U.F y)ˣ :=
    Units.mk0 (U.regular r y) ((map_ne_zero_iff _
      (IsFractionRing.injective (discAt y) (U.F y))).mpr (hr y))
  refine ⟨U.units.symm (MulEquiv.piUnits.symm x), ?_⟩
  rw [MulEquiv.apply_symm_apply]
  rfl

attribute [local instance] CompletedFibre.fibreAlgebra
attribute [local instance] LocalField.field LocalField.fromDisc LocalField.fromBase
  LocalField.fromGeneric LocalField.fraction LocalField.discTower LocalField.genericTower
  LocalField.normal LocalField.algebraic

variable [IsDedekindDomain A] [IsDedekindDomain D] [Module.Finite A D]
  [Module.IsTorsionFree A D] (p : Ideal A) [p.IsMaximal] [Fact (p ≠ 0)]
  (d : AdicCompletion p A ≃+* O)

theorem all_charts (D : Type) [CommRing D] [IsDedekindDomain D] [Algebra A D]
    [Algebra ℂ D] [Algebra.FiniteType ℂ D] [Module.Finite A D] [Module.IsTorsionFree A D] :
    ∃ dy : ∀ y : p.primesOver D, discAt y ≃+* O, ∀ y : p.primesOver D, ComplexChart y.val (dy y) := by
  choose dy hy using fun y : p.primesOver D => exists_chart_above p (Fact.out : p ≠ 0) y
  exact ⟨dy, hy⟩

variable (M : Type) [Field M] [Algebra A M] [Algebra (AdicCompletion p A) M]
  [IsFractionRing (AdicCompletion p A) M] [IsScalarTower A (AdicCompletion p A) M]
  (dy : ∀ y : p.primesOver D, discAt y ≃+* O)
  (hy : ∀ y : p.primesOver D, ComplexChart y.val (dy y))

abbrev families (y : p.primesOver D) := (fibres p y M d (dy y)).F

def model [IsDomain (AdicCompletion p A)]
    (hy : ∀ y : p.primesOver D, ComplexChart y.val (dy y)) : Model p M D where
  F := families p d M dy
  dy := dy
  constants := hy
  e := punctured p D M (families p d M dy)
  affine := punctured_one p D M (families p d M dy)

end Liu1912.Curve
