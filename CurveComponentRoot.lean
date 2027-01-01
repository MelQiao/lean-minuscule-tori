module

public import CurveCartanOpen

/-! A specified root vanishing in a specified component produces the
corresponding reflection inside that component's stabilizer H. The
integral extension over D still comes from the full ambient group. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme
open CurveGlobal Quadratic PowerSeries

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : Y ⟶ X) [AlgebraicGeometry.Surjective f]
    {G : Type} [Group G] [Finite G] (H : Subgroup G) (ρ : H →* Aut Y)
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P]
    [MulSemiringAction G P] [Algebra.IsIntegral D P]
    (y : Y) (h : D →+* X.presheaf.stalk (f y)) (τ : P →+* Y.functionField)
    (he : ∀ a, τ (algebraMap D P a) = genericPull f
      (algebraMap (X.presheaf.stalk (f y)) X.functionField (h a)))
    (hτ : ∀ (g : H) a, genericPull (ρ g).asIso.hom (τ a) = τ (g⁻¹ • a))
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [AlgebraicGeometry.IsFinite f]
    [Smooth (f ≫ π)] [IsSeparated (f ≫ π)] (hdim : topologicalKrullDim X = 1)
    (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (orbit : EtaleOrbit f ρ) (hx : IsClosed {f y})
    {R : Type} [Fintype R] [MulAction G R] (α : R → P)
    (ha : ∀ (g : G) b, α (g • b) = g • α b)
    (D₀ : D) (hD : algebraMap D P D₀ = ∏ b, α b)
    (h₁ : Irreducible (algebraMap (X.presheaf.stalk (f y)) (completedAt (f y)) (h D₀)))
    {l : ℕ} {simple : Fin l → G} (S : Roots R simple)
    (hlin : equations S.relations α)
    (opposite : ∀ b, S.s (S.s b • b) = S.s b)
    (hw : ∀ g, (ρ g).asIso.hom y = y → g.val ∈ Subgroup.closure (Set.range simple))

include π he hτ hdim hf orbit hx ha hD h₁ hlin opposite hw in
set_option maxHeartbeats 1400000 in
theorem component_root (a : R) (b : Y.presheaf.stalk y)
    (hb : algebraMap _ Y.functionField b = τ (α a)) (hz : ¬ IsUnit b) :
    inertiaSize ρ y = 2 ∧ ∃ g : H, g.val = S.s a ∧ g ≠ 1 ∧ ExactInertia ρ y g := by
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  obtain ⟨g, v, ⟨w, dc, hgen, _, hv⟩, hg, hm, prod, act⟩ :=
    formal_cartan f ρ y h τ he hτ π hdim hf orbit hx α (fun g : H => ha g.val) D₀ hD h₁
  let r := fun c => v (α c)
  have period (m : ℕ) (em : g.val⁻¹ ^ m = 1) : inertiaSize ρ y ∣ m := by
    apply hm
    apply Subtype.ext
    simpa only [inv_pow, inv_eq_one, Subgroup.coe_pow, Subgroup.coe_one] using em
  have lin := coeff_mem (equations_map hlin v)
  obtain ⟨e, c, eg, hc⟩ := S.simple_zero (inertiaSize_pos ρ y) r prod lin g.val⁻¹
    (Subgroup.inv_mem _ (hw g hg)) act period
  have z : coeff 0 (r a) = 0 := by
    have eq : w (α a) = b := IsFractionRing.injective _ _ ((hgen _).trans hb.symm)
    rw [coeff_zero_eq_constantCoeff, ← not_ne_iff, ← isUnit_iff_ne_zero,
      ← isUnit_iff_constantCoeff, show r a = _ from hv (α a), eq, isUnit_map_iff, isUnit_map_iff]
    exact hz
  rw [e] at prod
  obtain ⟨_, _, _, _, units⟩ := S.only_pair r lin prod a z
  have ec : S.s c = S.s a := by
    by_cases h : c = a
    · rw [h]
    by_cases h' : c = S.s a • a
    · rw [h', opposite]
    have hu := isUnit_iff_constantCoeff.mp (units c h h')
    rw [← coeff_zero_eq_constantCoeff, hc] at hu
    exact (not_isUnit_zero hu).elim
  have ne : g ≠ 1 := by
    intro h'
    have := hm 1 (by rw [pow_one, h'])
    rw [e] at this
    norm_num at this
  let _ := pointAction ρ
  exact ⟨e, g, by rw [← inv_inv g.val, eg, ec, S.inv], ne,
    Curve.small_stabilizer (j := y) ne hg e.le⟩

end Liu1912.Cartan
