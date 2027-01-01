module

public import CurveStalkRoot
public import CurveBothSigns
public import CurveAtlasParameter

/-! Read the root and the local unit on the curve, then compare
with either formal coordinate for any prescribed bottom germ. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme Quadratic IsLocalRing
set_option maxHeartbeats 2400000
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

local notation "m" => maximalIdeal (Y.presheaf.stalk y)
local notation "a₀" => algebraMap (X.presheaf.stalk (f y)) (completedAt (f y))
local notation "b₀" => algebraMap (Y.presheaf.stalk y) (completedAt y)

include hdim hf reg in
theorem AtBranch.stalk (H : AtBranch A i f sq S ρ y hx) :
    ∃ (a : V) (ha : i a = genericPoint Y) (k : R)
      (e : ExactInertia ρ y (S.s k)) (w : P →+* Y.presheaf.stalk y),
      S.s k ≠ 1 ∧
      (∀ b, algebraMap (Y.presheaf.stalk y) Y.functionField (w b) =
        read i (𝟙 V) ha f (sq.trans (Category.id_comp q).symm) (A.frame (f y) hx) b) ∧
      let r := w (α k)
      Ideal.span {r} = m ∧
      pointPull (ρ (S.s k)).asIso.hom ((e _).mpr (.inr rfl)) r = -r ∧
      (maximalIdeal (X.presheaf.stalk (f y))).map (f.stalkMap y).hom = m ^ 2 ∧
      ∀ t, Ideal.span {t} = maximalIdeal (X.presheaf.stalk (f y)) →
        (∃ u, stalkPull f y (a₀ t) = u ^ 2) ∧
        (∃! c, IsUnit c ∧ r ^ 2 = (f.stalkMap y).hom t * c ∧
          ∀ u, stalkPull f y (a₀ t) = u ^ 2 →
          ∃! b, IsUnit b ∧ b₀ r = u * stalkPull f y b ∧ b₀ c = stalkPull f y (b ^ 2)) ∧
        ∃! d : completedAt (f y) ≃+* O, ComplexDisc π (f y) d ∧ d (a₀ t) = PowerSeries.X ∧
          ∀ u, stalkPull f y (a₀ t) = u ^ 2 →
          ∃! dc, BranchChart π f y (a₀ t) (ρ (S.s k)).asIso.hom
            ((e _).mpr (.inr rfl)) d dc ∧ dc u = PowerSeries.X := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  obtain ⟨a, ha, _, k, hn, e, w, ⟨gen, _, _, hirr, _, _, sign, _⟩, _⟩ := H
  have chart (t : completedAt (f y)) (ht : Irreducible t) :
      ∃ d dc, BranchChart π f y t (ρ (S.s k)).asIso.hom ((e _).mpr (.inr rfl)) d dc := by
    obtain ⟨d, _, _, _, br⟩ := geometric_parameters π f hdim ρ hf reg.affine_orbit y hx t ht
    obtain ⟨dc, _, c, _⟩ := br (S.s k) hn e
    exact ⟨d, dc, c⟩
  obtain ⟨t₀, ht₀⟩ := exists_parameter π hdim (f y) hx
  obtain ⟨_, dc₀, C₀⟩ := chart t₀ ht₀
  have haus := IsHausdorff.of_isLocalRing m (Y.presheaf.stalk y) (Ideal.IsMaximal.ne_top inferInstance)
  have inj : Function.Injective b₀ := AdicCompletion.of_injective _ _
  refine ⟨a, ha, k, e, w, hn, gen, (stalk_parameter_iff dc₀ _).mpr hirr,
    inj ?_, C₀.stalk, fun t ht => ?_⟩
  · rw [completedPull, FormalMap.pull_affine, ← map_neg] at sign
    exact sign
  · obtain ⟨d, dc, C⟩ := chart _ (parameter_of_stalk π hdim (f y) hx t ht)
    obtain ⟨u, _, _, sqr, _⟩ := C.square
    exact ⟨⟨u, sqr⟩, (C.odd_stalk t _ hirr sign).2.2, d, ⟨C.base, C.parameter, C.choose_sign⟩,
      fun d' h => h.1.unique C.base h.2.1 C.parameter⟩

end Liu1912.Cartan

