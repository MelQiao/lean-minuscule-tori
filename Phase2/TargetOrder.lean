module

public import TargetCharacters
public import DiscInvariants
public import Mathlib.RingTheory.Valuation.LocalSubring

/-! Order zero on a geometric character is the unit test in a
valuation ring dominating the local power series ring. -/

@[expose] public section
noncomputable section
namespace Liu1912.Target
open Quadratic
open scoped TensorProduct
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {Ω : Type} [Field Ω]

section
variable {F A : Type} [Field F] [Algebra F Ω] [CommRing A] [Bialgebra F A]

def unitTest (V : ValuationSubring Ω) (p : A →ₐ[F] F) : Prop :=
  ∀ χ : Character Ω (Ω ⊗[F] A), V.valuation (extendPoint Ω p (χ (.single 1 1))) = 1

end

variable [Algebra L Ω]

def discMap (Ω : Type) [Field Ω] [Algebra L Ω] : O →+* Ω :=
  (algebraMap L Ω).comp (HahnSeries.ofPowerSeries ℤ ℂ)

def Dominates (V : ValuationSubring Ω) : Prop :=
  ∃ h : ∀ a, discMap Ω a ∈ V.toSubring, IsLocalHom ((discMap Ω).codRestrict V.toSubring h)

theorem exists_dominating (Ω : Type) [Field Ω] [Algebra L Ω] :
    ∃ V : ValuationSubring Ω, Dominates V :=
  IsLocalRing.exists_factor_valuationRing (discMap Ω)

variable (V : ValuationSubring Ω) (hv : Dominates V)

include hv in
theorem disc_test {f : O} (hf : f ≠ 0) :
    V.valuation (algebraMap L Ω (f : L)) = 1 ↔ (f : L).order = 0 := by
  obtain ⟨h, hh⟩ := hv
  let g := (discMap Ω).codRestrict V.toSubring h
  exact (V.valuation_eq_one_iff (g f)).symm.trans
    ((isUnit_map_iff g f).trans (disc_unit_iff hf))

include hv in
theorem zero_order {z : L} (hz : z ≠ 0) :
    V.valuation (algebraMap L Ω z) = 1 ↔ z.order = 0 := by
  have aux (a : L) (ha : a ≠ 0) (h : 0 ≤ a.order) :
      V.valuation (algebraMap L Ω a) = 1 ↔ a.order = 0 := by
    obtain ⟨f, rfl⟩ := (coe_iff_order_nonneg a).mpr h
    exact disc_test V hv (fun e => ha (by rw [e, map_zero]))
  by_cases h : 0 ≤ z.order
  · exact aux z hz h
  have hi : (z⁻¹).order = -z.order := by
    have he := HahnSeries.order_mul hz (inv_ne_zero hz)
    rw [mul_inv_cancel₀ hz, HahnSeries.order_one] at he
    omega
  have ht := aux z⁻¹ (inv_ne_zero hz) (by rw [hi]; omega)
  rw [map_inv₀, map_inv₀, inv_eq_one, hi, neg_eq_zero] at ht
  exact ht

variable {A M : Type} [CommRing A] [Bialgebra L A] [AddCommGroup M]
  (e : AddMonoidAlgebra L M ≃ₐc[L] A)

/-- Test all geometric homomorphisms to Gₘ, without choosing a basis. -/
abbrev GeometricUnit (p : A →ₐ[L] L) : Prop := unitTest V p

theorem monomial_ne_zero (p : A →ₐ[L] L) (x : M) : p (e (mon M x)) ≠ 0 :=
  (((Group.isUnit (Multiplicative.ofAdd x)).map (AddMonoidAlgebra.of L M)).map e |>.map p).ne_zero

include hv in
theorem geometric_unit_iff (p : A →ₐ[L] L) :
    GeometricUnit V p ↔ ∀ x, (p (e (mon M x))).order = 0 := by
  have test (x : M) :
      V.valuation (extendPoint Ω p (power (extendSplit Ω e) x (.single 1 1))) = 1 ↔
        (p (e (mon M x))).order = 0 := by
    rw [character_value]
    exact zero_order V hv (monomial_ne_zero e p x)
  constructor
  · exact fun h x => (test x).mp (h _)
  · intro h χ
    obtain ⟨x, rfl, _⟩ := all_characters Ω e χ
    exact (test x).mpr (h x)

end Liu1912.Target
