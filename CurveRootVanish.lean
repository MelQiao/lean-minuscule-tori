module

public import CurveProperUnit

/-! For each root, the ratio of the product of all root sections to
the appropriate power of this root section is independent of the local
frame. One discriminant zero suffices to force a zero of every root on
the same proper integral component. No assertion about the degree of a
line bundle or about transitivity on the set of roots is needed. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme

variable {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] {K : Type} [Field K]
    (π : Y ⟶ Spec (.of K)) [UniversallyClosed π] {R : Type} [Fintype R]
    (r : ∀ y : Y, IsClosed {y} → R → Y.presheaf.stalk y)
    (transition : ∀ (y : Y) (hy : IsClosed {y}) (w : Y) (hw : IsClosed {w}),
      ∃ u : Y.functionField, u ≠ 0 ∧ ∀ b,
        algebraMap (Y.presheaf.stalk y) Y.functionField (r y hy b) =
        u * algebraMap (Y.presheaf.stalk w) Y.functionField (r w hw b))
    (branch : ∃ (w : Y) (hw : IsClosed {w}), (∏ b, r w hw b) ≠ 0 ∧ ¬ IsUnit (∏ b, r w hw b))

include π transition branch in
theorem exists_root_zero (a : R) :
    ∃ (y : Y) (hy : IsClosed {y}), ¬ IsUnit (r y hy a) := by
  by_contra! no
  obtain ⟨w, hw, hp, hnu⟩ := branch
  let j (y : Y) := algebraMap (Y.presheaf.stalk y) Y.functionField
  let n := Fintype.card R
  let z := j w (∏ b, r w hw b) / j w (r w hw a) ^ n
  have hn := ((no w hw).map (j w)).ne_zero
  have hz : z ≠ 0 := div_ne_zero
    ((map_ne_zero_iff (j w) (IsFractionRing.injective _ _)).mpr hp) (pow_ne_zero n hn)
  have formula (y : Y) (hy : IsClosed {y}) :
      j y (∏ b, r y hy b) = z * j y (r y hy a) ^ n := by
    obtain ⟨u, _, e⟩ := transition y hy w hw
    change ∀ b, j y (r y hy b) = u * j w (r w hw b) at e
    rw [map_prod, e a, mul_pow, mul_left_comm, show z * j w (r w hw a) ^ n =
      j w (∏ b, r w hw b) from div_mul_cancel₀ _ (pow_ne_zero n hn)]
    simp only [e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, map_prod, n]
  have regular (y : Y) (hy : IsClosed {y}) :
      ∃ b : Y.presheaf.stalk y, j y b = z := by
    obtain ⟨u, hu⟩ := ((no y hy).pow n).exists_right_inv
    refine ⟨(∏ b, r y hy b) * u, ?_⟩
    rw [map_mul, formula y hy, mul_assoc, ← map_pow, ← map_mul, hu, map_one, mul_one]
  obtain ⟨b, hb⟩ := regular w hw
  have hu := isUnit_of_regular_closed π hz regular w b hb
  have eq : (∏ c, r w hw c) = b * r w hw a ^ n := by
    apply IsFractionRing.injective (Y.presheaf.stalk w) Y.functionField
    rw [formula w hw, map_mul, map_pow, hb]
  exact hnu (eq.symm ▸ hu.mul ((no w hw).pow n))

end Liu1912.Cartan
