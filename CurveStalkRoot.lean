module

public import CurveStalkIndex
public import CurveOddUnit

/-! Local-ring form of the normalization. A simple odd germ r is
a parameter already in the stalk. For a parameter t of the bottom
stalk, r² = c f*t for a uniquely determined stalk unit c. Only
after completion is c identified with the pullback of a square. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory Quadratic Curve IsLocalRing

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    {π : X ⟶ Spec (.of ℂ)} {f : Y ⟶ X} {y : Y} {s : Y ⟶ Y} {hs : s y = y}
    {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (t : X.presheaf.stalk (f y)) (r : Y.presheaf.stalk y)
    (C : BranchChart π f y (algebraMap _ (completedAt (f y)) t) s hs d dc)
    (hr : Irreducible (algebraMap _ (completedAt y) r))
    (sign : completedPull s hs (algebraMap _ (completedAt y) r) =
      -(algebraMap _ (completedAt y) r))

local notation "B" => Y.presheaf.stalk y
local notation "a₀" => algebraMap (X.presheaf.stalk (f y)) (completedAt (f y))
local notation "b₀" => algebraMap (Y.presheaf.stalk y) (completedAt y)

include C hr sign in
theorem BranchChart.odd_stalk :
    Ideal.span {r} = maximalIdeal B ∧ pointPull s hs r = -r ∧
    ∃! c : B, IsUnit c ∧ r ^ 2 = (f.stalkMap y).hom t * c ∧
      ∀ u, stalkPull f y (a₀ t) = u ^ 2 →
      ∃! b, IsUnit b ∧ b₀ r = u * stalkPull f y b ∧ b₀ c = stalkPull f y (b ^ 2) := by
  have dom := dc.injective.isDomain dc.toRingHom
  have := IsHausdorff.of_isLocalRing (maximalIdeal B) B (Ideal.IsMaximal.ne_top inferInstance)
  have inj : Function.Injective b₀ := AdicCompletion.of_injective _ _
  have domB : IsDomain B := inj.isDomain b₀
  have ht := (stalk_parameter_iff d t).mpr
    ((MulEquiv.irreducible_iff d).mp (C.parameter.symm ▸ PowerSeries.irreducible_X))
  have h := (stalk_parameter_iff dc r).mpr hr
  refine ⟨h, inj ?_, ?_⟩
  · rw [completedPull, FormalMap.pull_affine, ← map_neg] at sign
    exact sign
  have eq := C.stalk
  rw [← ht, Ideal.map_span, Set.image_singleton, ← h,
    Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton] at eq
  obtain ⟨c, hc⟩ := eq
  have pull : b₀ ((f.stalkMap y).hom t) = stalkPull f y (a₀ t) :=
    (FormalMap.pull_affine _ _ _).symm
  have ne : b₀ ((f.stalkMap y).hom t) ≠ 0 := by
    obtain ⟨u, hu, _, e, _⟩ := C.square
    rw [pull, e]
    exact pow_ne_zero _ hu.ne_zero
  refine ⟨c.val, ⟨c.isUnit, hc.symm, fun u sq => ?_⟩, ?_⟩
  · obtain ⟨b, ⟨hb, eb⟩, uniq⟩ := Cartan.odd_unit C _ hr sign u sq
    refine ⟨b, ⟨hb, eb, mul_left_cancel₀ ne ?_⟩, fun z hz => uniq z ⟨hz.1, hz.2.1⟩⟩
    rw [← map_mul, hc, map_pow, eb, mul_pow, map_pow, pull, sq]
  · rintro z ⟨_, hz, _⟩
    exact inj (mul_left_cancel₀ ne (by rw [← map_mul, ← map_mul, ← hz, hc]))

end Liu1912.CurveScheme

