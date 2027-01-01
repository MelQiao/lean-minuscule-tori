module

public import CurveOrders

/-! Detect a zero component and a genuine pole, and check the orders
against the affine model at the very same points. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveFibre
open AlgebraicGeometry CategoryTheory CurveScheme Curve Fibre.Affine Quadratic
open LocalFactors FreeAbelianGroup

variable {X Z : Scheme.{0}} {l : Z ⟶ X} {x : X}
  (d : ∀ z : Points l x, completedAt z.val ≃+* O)

include d in
theorem one_bad_coordinate (w z : Points l x) (hne : z ≠ w) :
    ∃ a : Functions l x, a ≠ 0 ∧ ¬ IsUnit (regular l x a) ∧
        (series w (d w) (regular l x a)).order = 0 := by
  classical
  let a := Function.update (fun v : Points l x => (1 : completedAt v.val)) w 0
  have hw : a w = 0 := Function.update_self _ _ _
  have hz : a z = 1 := Function.update_of_ne hne _ _
  refine ⟨a, ?_, fun h => (regular_unit_iff d a |>.mp h w) hw, ?_⟩
  · intro h
    have e := congrArg (d z) (congrFun h z)
    rw [hz, Pi.zero_apply, map_zero, map_one] at e
    exact one_ne_zero e
  · rw [series_regular, hw, map_zero, map_zero, HahnSeries.order_zero]

variable [Finite (Points l x)]

theorem parameter_has_pole {w : Points l x} {a : Functions l x} (ha : Test l w a) :
    ¬ IsUnit a ∧ ∃ u : (Meromorphic l x)ˣ,
      u.val = regular l x a ∧ orders d u⁻¹ = -FreeAbelianGroup.of w ∧
      ¬ ∃ r : Functions l x, regular l x r = (u⁻¹).val := by
  classical
  obtain ⟨u, hu, h⟩ := test_orders d ha
  have h1 : orders d 1 = 0 := (orders_zero_iff d _).mpr ⟨1, map_one _⟩
  have hi : orders d u⁻¹ = -FreeAbelianGroup.of w := by
    have he := orders_mul d u⁻¹ u
    rw [inv_mul_cancel, h1, h] at he
    exact eq_neg_of_add_eq_zero_left he.symm
  refine ⟨fun h => ha.parameter.not_isUnit (Pi.isUnit_iff.mp h w), u, hu, hi, ?_⟩
  rintro ⟨r, hr⟩
  have hc := orders_coeff d u⁻¹ w
  rw [hi, map_neg, toFinsupp_of, Finsupp.neg_apply, Finsupp.single_eq_same, ← hr, series_regular] at hc
  have hp := order_coe_nonneg (d w (r w))
  omega

variable {A D : Type} [CommRing A] [CommRing D] [Algebra A D] [Algebra ℂ D]
  {p : Ideal A} {F : Type} [Field F] [Algebra A F]
  (M : Model p F D) (e : p.primesOver D ≃ Points l x)
  (v : ∀ q, completedAt (e q).val ≃+* discAt q)

theorem affine_order (q : p.primesOver D) (u : (Meromorphic l x)ˣ) :
    toFinsupp (orders d u) (e q) = (M.v q).val
      (component (Units.mapEquiv (factorEquiv M e v).toMulEquiv u) q) := by
  rw [orders_coeff, series_order (e q) ((v q).trans (M.dy q)) (d _), factor_series]
  rfl

end Liu1912.CurveFibre
