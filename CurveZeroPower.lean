module

public import CurveProperUnit
public import CurveDisc

/-! On a proper integral curve a nowhere vanishing section of a
positive power of a line bundle precludes any nonzero section of
the line bundle vanishing at even one point. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme


variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Spec (.of ℂ)) [IsProper π] (n : ℕ) (hn : 0 < n)
    (v d : ∀ x : X, IsClosed {x} → X.presheaf.stalk x)
    (transition : ∀ (x : X) (hx : IsClosed {x}) (y : X) (hy : IsClosed {y}),
      ∃ u : X.functionField, u ≠ 0 ∧
        algebraMap (X.presheaf.stalk x) X.functionField (v x hx) =
          u * algebraMap (X.presheaf.stalk y) X.functionField (v y hy) ∧
        algebraMap (X.presheaf.stalk x) X.functionField (d x hx) =
          u ^ n * algebraMap (X.presheaf.stalk y) X.functionField (d y hy))
    (nonzero : ∃ (x : X) (hx : IsClosed {x}), v x hx ≠ 0)
    (zero : ∃ (x : X) (hx : IsClosed {x}), ¬ IsUnit (v x hx))

include π hn transition nonzero zero in
theorem power_zero : ∃ (x : X) (hx : IsClosed {x}), ¬ IsUnit (d x hx) := by
  by_contra! unit
  obtain ⟨x, hx, hv⟩ := nonzero
  let j (x : X) := algebraMap (X.presheaf.stalk x) X.functionField
  let z := j x (v x hx) ^ n / j x (d x hx)
  have hz : z ≠ 0 := div_ne_zero
    (pow_ne_zero n ((map_ne_zero_iff (j x) (IsFractionRing.injective _ _)).mpr hv))
    ((unit x hx).map (j x)).ne_zero
  have formula (y : X) (hy : IsClosed {y}) :
      j y (v y hy) ^ n = z * j y (d y hy) := by
    obtain ⟨u, _, e, f⟩ := transition y hy x hx
    change j y (v y hy) = u * j x (v x hx) at e
    change j y (d y hy) = u ^ n * j x (d x hx) at f
    rw [e, mul_pow, f, mul_left_comm z,
      show z * j x (d x hx) = _ from div_mul_cancel₀ _ ((unit x hx).map (j x)).ne_zero]
  have regular (y : X) (hy : IsClosed {y}) : ∃ b : X.presheaf.stalk y, j y b = z := by
    obtain ⟨b, hb⟩ := (unit y hy).exists_right_inv
    exact ⟨v y hy ^ n * b, by rw [map_mul, map_pow, formula y hy, mul_assoc, ← map_mul,
      hb, map_one, mul_one]⟩
  obtain ⟨y, hy, hn'⟩ := zero
  obtain ⟨b, hb⟩ := regular y hy
  have he : v y hy ^ n = b * d y hy := by
    apply IsFractionRing.injective (X.presheaf.stalk y) X.functionField
    rw [map_pow, formula y hy, map_mul, hb]
  exact hn' (isUnit_of_dvd_unit (dvd_pow_self _ hn.ne') (he.symm ▸
    (isUnit_of_regular_closed π hz regular y b hb).mul (unit y hy)))

end Liu1912.Cartan
