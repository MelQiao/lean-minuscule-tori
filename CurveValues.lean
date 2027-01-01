module

public import CurveOrders

/-! Transport of the geometric divisor by a ring comparison. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveFibre
open AlgebraicGeometry CategoryTheory CurveScheme Quadratic FreeAbelianGroup

variable {X Z : Scheme.{0}} {l : Z ⟶ X} {x : X} {E : Type} [CommRing E]
  (e : E ≃+* Meromorphic l x) [Finite (Points l x)]
  (v : ∀ z : Points l x, completedAt z.val ≃+* O)

def unitEquiv (e : E ≃+* Meromorphic l x) : Eˣ ≃* (Meromorphic l x)ˣ :=
  Units.mapEquiv e.toMulEquiv

def valuation (a : Eˣ) : Words (Points l x) := orders v (unitEquiv e a)

theorem valuation_coeff (a : Eˣ) (z : Points l x) :
    toFinsupp (valuation e v a) z = (series z (v z) (e a.val)).order :=
  orders_coeff v (unitEquiv e a) z

theorem valuation_onto : Function.Surjective (valuation e v) :=
  (orders_onto v).comp (unitEquiv e).surjective

theorem valuation_mul (a b : Eˣ) :
    valuation e v (a * b) = valuation e v a + valuation e v b := by
  rw [valuation, map_mul, orders_mul]
  rfl

theorem valuation_independent (v' : ∀ z : Points l x, completedAt z.val ≃+* O)
    (a : Eˣ) : valuation e v a = valuation e v' a := orders_independent v v' (unitEquiv e a)

theorem valuation_zero (a : Eˣ) :
    valuation e v a = 0 ↔ ∃ r : (Functions l x)ˣ, regular l x r.val = e a.val :=
  orders_zero_iff v (unitEquiv e a)

theorem valuation_test {w : Points l x} {a : Functions l x} (ha : Test l w a) :
    ∃ u : Eˣ, e u.val = regular l x a ∧ valuation e v u = FreeAbelianGroup.of w := by
  obtain ⟨u, he, ho⟩ := test_orders v ha
  obtain ⟨q, rfl⟩ := (unitEquiv e).surjective u
  exact ⟨q, he, ho⟩

end Liu1912.CurveFibre
