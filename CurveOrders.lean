module

public import CurveMeromorphic

/-! The divisor of a meromorphic unit. Evaluate the normalized order
at each point of the actual fibre before pulling back by any label. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveFibre
open AlgebraicGeometry CategoryTheory CurveScheme Curve Fibre.Affine Quadratic
open LocalFactors FreeAbelianGroup

variable {X Z : Scheme.{0}} {l : Z ⟶ X} {x : X}
  (d : ∀ z : Points l x, completedAt z.val ≃+* O)

def allSeries : Meromorphic l x ≃+* (Points l x → L) :=
  RingEquiv.piCongrRight fun z => IsFractionRing.ringEquivOfRingEquiv (d z)

theorem allSeries_apply (a : Meromorphic l x) (z : Points l x) :
    allSeries d a z = series z (d z) a := rfl

include d in
theorem regular_unit_iff (a : Functions l x) :
    IsUnit (regular l x a) ↔ ∀ z, a z ≠ 0 := by
  rw [← isUnit_map_iff (allSeries d) _, Pi.isUnit_iff]
  exact forall_congr' fun z => by
    rw [allSeries_apply, series_regular, isUnit_iff_ne_zero,
      map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective, map_ne_zero_iff _ (d z).injective]

variable [Finite (Points l x)]

def orders (a : (Meromorphic l x)ˣ) : Words (Points l x) :=
  divisorOn (fun _ => upstairs) (Equiv.refl (Points l x)) (Units.mapEquiv (allSeries d).toMulEquiv a)

theorem orders_coeff (a : (Meromorphic l x)ˣ) (z : Points l x) :
    toFinsupp (orders d a) z = (series z (d z) a.val).order :=
  coeff (fun _ => upstairs) (Equiv.refl (Points l x))
    (Units.mapEquiv (allSeries d).toMulEquiv a) z

theorem orders_independent (d' : ∀ z : Points l x, completedAt z.val ≃+* O)
    (a : (Meromorphic l x)ˣ) : orders d a = orders d' a := by
  apply (equivFinsupp _).injective
  ext z
  exact (orders_coeff d a z).trans ((series_order z (d' z) (d z) a.val).trans
    (orders_coeff d' a z).symm)

theorem orders_onto : Function.Surjective (orders d) :=
  (divisor_onto (fun _ => upstairs) (Equiv.refl (Points l x))).comp
    (Units.mapEquiv (allSeries d).toMulEquiv).surjective


theorem orders_mul (a b : (Meromorphic l x)ˣ) :
    orders d (a * b) = orders d a + orders d b := by
  apply (equivFinsupp _).injective
  ext z
  change toFinsupp (orders d (a * b)) z = toFinsupp (orders d a + orders d b) z
  rw [map_add, Finsupp.add_apply, orders_coeff, orders_coeff, orders_coeff,
    Units.val_mul, map_mul, HahnSeries.order_mul
      (a.isUnit.map (series z (d z))).ne_zero (b.isUnit.map (series z (d z))).ne_zero]

theorem orders_zero_iff (a : (Meromorphic l x)ˣ) :
    orders d a = 0 ↔ ∃ r : (Functions l x)ˣ, regular l x r.val = a.val := by
  constructor
  · intro ha
    have he (z : Points l x) : ∃ r : completedAt z.val,
        IsUnit r ∧ (d z r : L) = series z (d z) a.val := by
      have ho := (orders_coeff d a z).symm
      rw [ha, map_zero, Finsupp.zero_apply] at ho
      obtain ⟨u, hu⟩ := (coe_iff_order_nonneg _).mpr ho.ge
      have hn := (a.isUnit.map (series z (d z))).ne_zero
      rw [← hu, map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective] at hn
      have hi := (disc_unit_iff hn).mpr (by rw [hu, ho])
      exact ⟨(d z).symm u, hi.map _, by rw [RingEquiv.apply_symm_apply, hu]⟩
    choose r hr he using he
    have h : IsUnit r := Pi.isUnit_iff.mpr hr
    refine ⟨h.unit, (allSeries d).injective ?_⟩
    funext z
    rw [allSeries_apply, series_regular]
    exact he z
  · rintro ⟨r, hr⟩
    apply (equivFinsupp _).injective
    ext z
    change toFinsupp (orders d a) z = toFinsupp 0 z
    rw [map_zero, Finsupp.zero_apply, orders_coeff, ← hr, series_regular]
    exact order_coe_of_unit ((Pi.isUnit_iff.mp r.isUnit z).map _)

theorem test_orders {w : Points l x} {a : Functions l x} (ha : Test l w a) :
    ∃ u : (Meromorphic l x)ˣ, u.val = regular l x a ∧ orders d u = FreeAbelianGroup.of w := by
  classical
  have h : IsUnit (regular l x a) := by
    apply (regular_unit_iff d a).mpr
    intro z
    by_cases he : z = w
    · subst z
      exact ha.parameter.ne_zero
    · rw [ha.elsewhere z he]
      exact (map_ne_zero_iff _ (d z).injective).mp (by rw [map_one]; exact one_ne_zero)
  refine ⟨h.unit, rfl, (equivFinsupp _).injective ?_⟩
  ext z
  change toFinsupp (orders d h.unit) z = toFinsupp (FreeAbelianGroup.of w) z
  rw [orders_coeff, IsUnit.unit_spec, series_regular, toFinsupp_of, Finsupp.single_apply]
  by_cases he : z = w
  · subst z
    rw [ite_eq_left rfl]
    exact order_coe_parameter (ha.parameter.map _)
  · rw [ite_eq_right (Ne.symm he), ha.elsewhere z he, map_one]
    exact order_coe_of_unit isUnit_one


end Liu1912.CurveFibre
