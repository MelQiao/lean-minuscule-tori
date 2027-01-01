module

public import CurveRootTransport

/-! The square-coordinate obstruction on the actual geometric cover.
If all uniformizers at x became squares in the upper function field, the
entire base field would do so, contrary to order one at a regular point. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory IsLocalRing CurveGlobal
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem all_square_of_parameters {A F K : Type} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field F] [Algebra A F] [IsFractionRing A F] [Field K]
    (j : F →+* K) (h : ∀ t : A, Irreducible t → IsSquare (j (algebraMap A F t))) :
    ∀ a, IsSquare (j a) := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible A
  have germ (a : A) : IsSquare (j (algebraMap A F a)) := by
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
      exact IsSquare.zero
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha ht
    have eq := (h _ ((show Associated t (t * u.val) from ⟨u, rfl⟩).irreducible ht)).div (h t ht)
    rw [map_mul, map_mul, mul_div_cancel_left₀ _
      ((map_ne_zero_iff j j.injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr ht.ne_zero))] at eq
    rw [map_mul, map_mul, map_pow, map_pow]
    exact eq.mul (IsSquare.pow n (h t ht))
  intro a
  obtain ⟨b, c, _, rfl⟩ := IsFractionRing.div_surjective A a
  rw [map_div₀]
  exact (germ b).div (germ c)

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] (hdim : topologicalKrullDim X = 1)
    {f : Y ⟶ X} [AlgebraicGeometry.Surjective f] [AlgebraicGeometry.IsFinite f]
    [Smooth (f ≫ π)] {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y} {U : X.Opens}
    (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (reg : RegularPart f ρ U)

include π hdim in
theorem dvr_stalk (x : X) (hx : IsClosed {x}) :
    IsDiscreteValuationRing (X.presheaf.stalk x) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨U, hU, hu, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
  let u : U := ⟨x, hu⟩
  have : Nonempty U := ⟨u⟩
  have := dedekind_sections hU hdim.le (smooth_normal π hdim.le)
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf u
  have := hU.isLocalization_stalk u
  have hp := (closed_prime hU u hx (by rw [hdim]; exact zero_lt_one)).2
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain Γ(X, U) hp
    (X.presheaf.stalk u)

include π hdim hf reg in
theorem RegularPart.nonsquare_parameter (x : X) (hx : IsClosed {x}) :
    ∃ t : X.presheaf.stalk x, Ideal.span {t} = maximalIdeal (X.presheaf.stalk x) ∧
      ¬ IsSquare (genericPull f (algebraMap _ X.functionField t)) := by
  have := dvr_stalk π hdim x hx
  by_contra! hall
  have all := all_square_of_parameters (A := X.presheaf.stalk x) (genericPull f)
    (fun t ht => hall t ht.maximalIdeal_eq.symm)
  have := LocallyOfFiniteType.jacobsonSpace π
  obtain ⟨w, hw⟩ := reg.connected.nonempty
  have ne : (U : Set X).Nonempty := ⟨f w, hw⟩
  obtain ⟨b, hb, hc⟩ := nonempty_inter_closedPoints (Z := (U : Set X)) ne U.isOpen.isLocallyClosed
  obtain ⟨z, rfl⟩ := f.surjective b
  have := dvr_stalk π hdim (f z) hc
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk (f z))
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have := smooth_normal_above π f hdim.le z
  obtain ⟨V, hV, hz, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f z) (by simp)
  obtain ⟨d, _⟩ := stalk_disc π hV hdim (smooth_normal π hdim.le) ⟨f z, hz⟩ hc
  have tpar := (stalk_parameter_iff d t).mp ht.maximalIdeal_eq.symm
  obtain ⟨_, _, _, ord, _⟩ := geometric_parameters π f hdim ρ hf reg.affine_orbit z hc _ tpar
  obtain ⟨_, _, irr, _⟩ := ord (fun g hg =>
    (reg.orbit z hb hc z rfl).unique hg (by rw [map_one]; rfl))
  obtain ⟨v, ev⟩ := (all (algebraMap (X.presheaf.stalk (f z)) X.functionField t)).exists_sq
  rw [genericPull_point f (y := z) rfl, CurveSpec.pointPull_self] at ev
  have integral : _root_.IsIntegral (Y.presheaf.stalk z) v :=
    IsIntegral.of_pow (n := 2) (by decide) (by rw [← ev]; exact isIntegral_algebraMap)
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp integral
  rw [← map_pow] at ev
  apply irr.not_isSquare
  rw [stalkPull, FormalMap.pull_affine, IsFractionRing.injective _ _ ev, map_pow]
  exact IsSquare.sq _

end Liu1912.CurveScheme

namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory IsLocalRing CurveScheme CurveGlobal
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {X Y V : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
    {f : Y ⟶ X} [AlgebraicGeometry.Surjective f] [AlgebraicGeometry.IsFinite f] [Smooth (f ≫ π)]
    (hdim : topologicalKrullDim X = 1)
    {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
    (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P] [MulSemiringAction G P]
    {q : V ⟶ X} {τ : G →* Aut V} {U : X.Opens} {i : V ⟶ Y} [IsOpenImmersion i]
    {sq : i ≫ f = q} {R : Type} [Fintype R] [MulAction G R] {α : R → P} {δ : D}
    {A : Atlas q τ U δ α} {l : ℕ} {simple : Fin l → G} {S : Roots R simple}
    (reg : RegularPart f ρ U) {y : Y} {hx : IsClosed {f y}}

include π hdim hf reg in
/-- A genuine branch parameter whose prescribed square coordinate exists
only after completion.  Even the correcting unit fails to be a rational square. -/
theorem AtBranch.stalk_obstruction (H : AtBranch A i f sq S ρ y hx) :
    ∃ t : X.presheaf.stalk (f y), Ideal.span {t} = maximalIdeal (X.presheaf.stalk (f y)) ∧
      ¬ IsSquare (genericPull f (algebraMap _ X.functionField t)) ∧
      ¬ IsSquare ((f.stalkMap y).hom t) ∧
      ∃ (k : R) (w : P →+* Y.presheaf.stalk y) (c : Y.presheaf.stalk y),
        Reads i f sq (A.frame (f y) hx) w ∧ S.s k ≠ 1 ∧ ExactInertia ρ y (S.s k) ∧
        let r := w (α k)
        Ideal.span {r} = maximalIdeal (Y.presheaf.stalk y) ∧
        IsUnit c ∧ r ^ 2 = (f.stalkMap y).hom t * c ∧
        ¬ IsSquare (algebraMap _ Y.functionField c) ∧
        ∃ (u : completedAt y) (b : completedAt (f y)), IsUnit b ∧
          stalkPull f y (algebraMap _ (completedAt (f y)) t) = u ^ 2 ∧
          algebraMap _ (completedAt y) r = u * stalkPull f y b ∧
          algebraMap _ (completedAt y) c = stalkPull f y (b ^ 2) := by
  obtain ⟨t, ht, ns⟩ := reg.nonsquare_parameter π hdim hf (f y) hx
  obtain ⟨a, ha, k, e, w, ne, gen, span, _, _, at_t⟩ := H.stalk π hdim hf reg
  obtain ⟨⟨u, hu⟩, ⟨c, ⟨hc, ec, factors⟩, _⟩, _⟩ := at_t t ht
  obtain ⟨b, ⟨hb, eb, eb'⟩, _⟩ := factors u hu
  refine ⟨t, ht, ns, ?_, k, w, c, ⟨a, ha, gen⟩, ne, e, span, hc, ec, ?_, u, b, hb, hu, eb, eb'⟩
  · intro sq'
    apply ns
    rw [genericPull_point f (y := y) rfl, CurveSpec.pointPull_self]
    exact sq'.map _
  · intro sq'
    apply ns
    let j := algebraMap (Y.presheaf.stalk y) Y.functionField
    have hq := ((IsSquare.sq (w (α k))).map j).div sq'
    rw [ec, map_mul, mul_div_cancel_right₀ _ (hc.map j).ne_zero] at hq
    rw [genericPull_point f (y := y) rfl, CurveSpec.pointPull_self]
    exact hq

end Liu1912.Cartan
