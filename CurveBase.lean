module

public import IntegralOrders
public import Mathlib.RingTheory.AdicCompletion.Algebra

/-! Transport a chosen parameter on the base to its Laurent field. -/

@[expose] public section
noncomputable section
namespace Liu1912.Curve
open Quadratic LocalFactors HahnSeries

def evenField : L ≃+* K := by
  let f : L →+* K :=
    { toFun := fun x => ⟨baseChange x, x, rfl⟩
      map_one' := Subtype.ext (map_one baseChange)
      map_zero' := Subtype.ext (map_zero baseChange)
      map_add' := fun x y => Subtype.ext (map_add baseChange x y)
      map_mul' := fun x y => Subtype.ext (map_mul baseChange x y) }
  exact RingEquiv.ofBijective f ⟨f.injective, fun x => by
    obtain ⟨y, h⟩ := x.property
    exact ⟨y, Subtype.ext h⟩⟩

theorem base_fraction :
    let _ := baseDisc.toAlgebra
    IsFractionRing O K := by
  let _ := baseDisc.toAlgebra
  let e : L ≃ₐ[O] K := AlgEquiv.ofRingEquiv (f := evenField) (fun _ => rfl)
  exact IsFractionRing.of_algEquiv e

variable {A : Type} [CommRing A] (p : Ideal A) (d : AdicCompletion p A ≃+* O)

theorem ramified_fraction :
    let _ := (baseDisc.comp d.toRingHom).toAlgebra
    IsFractionRing (AdicCompletion p A) K := by
  let _ := baseDisc.toAlgebra
  exact (IsFractionRing.isFractionRing_iff_of_base_ringEquiv K d.symm).mp base_fraction

theorem unramified_fraction :
    let _ := ((ofPowerSeries ℤ ℂ).comp d.toRingHom).toAlgebra
    IsFractionRing (AdicCompletion p A) L := by
  exact (IsFractionRing.isFractionRing_iff_of_base_ringEquiv L d.symm).mp inferInstance

end Liu1912.Curve
