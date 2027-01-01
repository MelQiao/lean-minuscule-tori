module

public import CurveCoordinates

/-! A local point of a finite cover in the quadratic field specializes
on the integral model. Its centre has ramification index at most two.
The only parameter used here is the one on the base. -/

@[expose] public section
noncomputable section
namespace Liu1912.Curve
open Quadratic PowerSeries IsLocalRing HahnSeries

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem extend_integral [Module.Finite A B] (a : A →+* O) (b : B →+* L)
    (h : ∀ x, b (algebraMap A B x) = (a x : L)) :
    ∃! v : B →+* O, (∀ x, (v x : L) = b x) ∧ v.comp (algebraMap A B) = a := by
  let _ := a.toAlgebra
  let _ : Algebra A L := Algebra.compHom L a
  have : IsScalarTower A O L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let g : B →ₐ[A] L := ⟨b, h⟩
  have hv (x : B) : ∃ y : O, (y : L) = b x := by
    have hi := (Algebra.IsIntegral.isIntegral (R := A) x).map g
    exact IsIntegrallyClosed.isIntegral_iff.mp (hi.tower_top (A := O))
  choose v hv using hv
  have inj := ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
  let f : B →+* O :=
    { toFun := v
      map_one' := inj ((hv 1).trans ((map_one b).trans (map_one _).symm))
      map_zero' := inj ((hv 0).trans ((map_zero b).trans (map_zero _).symm))
      map_add' := fun x y => inj (by rw [hv, map_add, map_add, hv, hv])
      map_mul' := fun x y => inj (by rw [hv, map_mul, map_mul, hv, hv]) }
  exact ⟨f, ⟨hv, RingHom.ext fun x => inj ((hv _).trans (h x))⟩,
    fun w hw => RingHom.ext fun x => inj ((hw.1 x).trans (hv x).symm)⟩

variable (p : Ideal A) [p.IsMaximal] (d : AdicCompletion p A ≃+* O)
  (v : B →+* O) (hv : v.comp (algebraMap A B) = discBaseChange.comp (chartMap p d))

include hv in
theorem centre_lies : ((maximalIdeal O).comap v).LiesOver p := by
  constructor
  ext x
  change x ∈ p ↔ ¬ IsUnit (v (algebraMap A B x))
  have he : v (algebraMap A B x) = discBaseChange (chartMap p d x) := DFunLike.congr_fun hv x
  rw [he]
  refine ((CompletedOrder.affine_centre p d x).symm.trans
    (CompletedOrder.vanish_disc (chartMap p d x))).trans ?_
  have hu (y : O) : IsUnit (discBaseChange y) ↔ IsUnit y := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
    change IsUnit (constantCoeff (PowerSeries.expand 2 two_ne_zero y)) ↔ _
    rw [PowerSeries.constantCoeff_expand]
  exact not_congr (hu _).symm

variable [IsDedekindDomain A] [IsDedekindDomain B] [Module.IsTorsionFree A B]
  (hp : p ≠ 0)

include hp hv in
theorem centre_bound (c : p.primesOver B) (hc : c.val = (maximalIdeal O).comap v) :
    c.val.ramificationIdx A ≤ 2 := by
  have le : p.map (algebraMap A B) ≤ c.val ^ c.val.ramificationIdx A := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx p c.val hp]
    exact Ideal.le_pow_ramificationIdx'
  have he := Ideal.map_mono (f := v) le
  rw [Ideal.map_map, hv, ← Ideal.map_map, ideal_chart, Ideal.map_span, Set.image_singleton,
    discBaseChange_X, Ideal.map_pow] at he
  have hr : c.val.map v ≤ Ideal.span {X} := by
    rw [← (irreducible_X (R := ℂ)).maximalIdeal_eq]
    exact Ideal.map_le_iff_le_comap.mpr hc.le
  have ht := he.trans (Ideal.pow_right_mono hr _)
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton] at ht
  exact (pow_dvd_pow_iff (X_ne_zero (R := ℂ)) irreducible_X.not_isUnit).mp ht

end Liu1912.Curve
