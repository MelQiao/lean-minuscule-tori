module

public import CurveExamples
public import CurveSquareChange
public import Mathlib.Algebra.Polynomial.Derivative

/-! A bottom coordinate for which the requested square root does
not belong to the function field of the upper curve. The map is
x = z² and the bottom parameter is t = x(1-x) at zero. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveExamples

section
open Polynomial
open scoped Polynomial

theorem not_polynomial_square (p : ℂ[X]) :
    p ^ 2 ≠ E (X * (1 - X)) := by
  intro h
  have e : p ^ 2 = X ^ 2 * (1 - X ^ 2) := by
    simpa only [E, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, map_sub, map_one,
      expand_X] using h
  have zero : eval 1 p = 0 := by
    have eq := congrArg (eval (1 : ℂ)) e
    simpa using eq
  have diff := congrArg (eval (1 : ℂ)) (congrArg derivative e)
  norm_num [derivative_mul, derivative_pow, zero] at diff

theorem not_rational_square {F : Type} [Field F] [Algebra ℂ[X] F] [IsFractionRing ℂ[X] F]
    (v : F) : v ^ 2 ≠ algebraMap ℂ[X] F (E (X * (1 - X))) := by
  intro h
  have integ : IsIntegral ℂ[X] v := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [h]; exact isIntegral_algebraMap)
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp integ
  rw [← map_pow] at h
  exact not_polynomial_square p (IsFractionRing.injective ℂ[X] F h)

end

open PowerSeries Quadratic

theorem formal_square :
    Irreducible ((X : O) * (1 - X)) ∧
    ∃ u : O, Irreducible u ∧ discBaseChange (X * (1 - X)) = u ^ 2 ∧ discTwist u = -u := by
  have unit : IsUnit ((1 : O) - X) := by rw [isUnit_iff_constantCoeff]; simp
  have ht := (show Associated (X : O) (X * (1 - X)) from ⟨unit.unit, rfl⟩).irreducible
    irreducible_X
  obtain ⟨a, ha, e⟩ := CurveScheme.base_rescale (RingEquiv.refl O) irreducible_X ht
  have fixed := (disc_fixed_iff _).mpr (show ∃ b, discBaseChange b = discBaseChange a from
    ⟨a, rfl⟩)
  refine ⟨ht, X * discBaseChange a,
    (show Associated X (X * discBaseChange a) from
      ⟨(ha.map discBaseChange).unit, rfl⟩).irreducible irreducible_X, ?_, ?_⟩
  · rw [e, map_mul, map_pow, discBaseChange_X, mul_pow]
  · rw [map_mul, fixed, discTwist_X, neg_mul]

end Liu1912.CurveExamples

