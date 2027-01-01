module

public import DiscInvariants
public import SheetOrders

/-! Deduce preservation of regular functions for all sheets from integrality
over the base disc, independently of the ramification index. -/

@[expose] public section
noncomputable section
namespace Liu1912.LocalFactors
open Quadratic HahnSeries

def baseDisc : O →+* K where
  toFun f := ⟨baseChange (f : L), ⟨(f : L), rfl⟩⟩
  map_zero' := Subtype.ext (by change baseChange ((ofPowerSeries ℤ ℂ) 0) = 0; rw [map_zero, map_zero])
  map_one' := Subtype.ext (by change baseChange ((ofPowerSeries ℤ ℂ) 1) = 1; rw [map_one, map_one])
  map_add' a b := Subtype.ext (map_add (baseChange.comp (ofPowerSeries ℤ ℂ)) a b)
  map_mul' a b := Subtype.ext (map_mul (baseChange.comp (ofPowerSeries ℤ ℂ)) a b)

variable {F : Type} [Field F] [Algebra K F]

def IntegralOrder (v : Order F) : Prop :=
  ∀ a, 0 ≤ v.val a → ((algebraMap K F).comp baseDisc).IsIntegralElem a.toMul.val

theorem regular_of_integral (i : F →ₐ[K] L) (v : Order F) (h : IntegralOrder v) :
    Regular i v := by
  have he : i.toRingHom.comp ((algebraMap K F).comp baseDisc) =
      baseChange.comp (ofPowerSeries ℤ ℂ) := RingHom.ext fun a => i.commutes (baseDisc a)
  intro a ha
  exact (integral_iff_pullback_regular _ _ he _).mp (h a ha)

end Liu1912.LocalFactors
