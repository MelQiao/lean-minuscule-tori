module

public import CurveCartanOpen
public import CurveOddUnit

/-! The root itself lives in the local ring, with its generic value
fixed by the Cartan projection. Its completed image is compared with
every prescribed base parameter and either square coordinate. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme
open CurveGlobal Quadratic

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : Y ⟶ X) [AlgebraicGeometry.Surjective f]
    {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y)
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P]
    [MulSemiringAction G P] [Algebra.IsIntegral D P]
    (y : Y) (h : D →+* X.presheaf.stalk (f y)) (τ : P →+* Y.functionField)
    (he : ∀ a, τ (algebraMap D P a) = genericPull f
      (algebraMap (X.presheaf.stalk (f y)) X.functionField (h a)))
    (hτ : ∀ (g : G) a, genericPull (ρ g).asIso.hom (τ a) = τ (g⁻¹ • a))
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [AlgebraicGeometry.IsFinite f]
    [Smooth (f ≫ π)] [IsSeparated (f ≫ π)] (hdim : topologicalKrullDim X = 1)
    (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (orbit : EtaleOrbit f ρ) (hx : IsClosed {f y})
    {R : Type} [Fintype R] [MulAction G R] (α : R → P)
    (ha : ∀ (g : G) b, α (g • b) = g • α b)
    (D₀ : D) (hD : algebraMap D P D₀ = ∏ b, α b)
    (h₁ : Irreducible (algebraMap (X.presheaf.stalk (f y)) (completedAt (f y)) (h D₀)))
    {l : ℕ} {simple : Fin l → G} (S : Roots R simple)
    (hlin : equations S.relations α)
    (hw : ∀ g, (ρ g).asIso.hom y = y → g ∈ Subgroup.closure (Set.range simple))

def RootAt : Prop :=
  inertiaSize ρ y = 2 ∧ ∃ a, S.s a ≠ 1 ∧
    ∃ hs : ExactInertia ρ y (S.s a), ∃! w : P →+* Y.presheaf.stalk y,
      (∀ b, algebraMap (Y.presheaf.stalk y) Y.functionField (w b) = τ b) ∧
      let r := fun b => algebraMap (Y.presheaf.stalk y) (completedAt y) (w (α b))
      S.s a • a ≠ a ∧ r (S.s a • a) = -r a ∧ Irreducible (r a) ∧
      Irreducible (r (S.s a • a)) ∧ (∀ b, b ≠ a → b ≠ S.s a • a → IsUnit (r b)) ∧
      completedPull (ρ (S.s a)).asIso.hom ((hs _).mpr (.inr rfl)) (r a) = -r a ∧
      ∀ t : completedAt (f y), Irreducible t →
        ∃ u : completedAt y, Irreducible u ∧ stalkPull f y t = u ^ 2 ∧
        completedPull (ρ (S.s a)).asIso.hom ((hs _).mpr (.inr rfl)) u = -u ∧
        ∀ z : completedAt y, stalkPull f y t = z ^ 2 →
          (z = u ∨ z = -u) ∧ ∃! b : completedAt (f y), IsUnit b ∧ r a = z * stalkPull f y b

include π he hτ hdim hf orbit hx ha hD h₁ hlin hw in
set_option maxHeartbeats 1600000 in
theorem root_parameter : RootAt f ρ y τ α S := by
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  obtain ⟨e, a, hn, hs, w, dc, hgen, _, hne, neg, ho, ho', unit⟩ :=
    cartan_pair f ρ y h τ he hτ π hdim hf orbit hx α ha D₀ hD h₁ S hlin hw
  let r := fun b => algebraMap (Y.presheaf.stalk y) (completedAt y) (w (α b))
  have inh : (ρ (S.s a)).asIso.hom y = y := (hs _).mpr (.inr rfl)
  have irr : Irreducible (r a) := (MulEquiv.irreducible_iff dc).mp (parameter_of_order ho)
  have flip : r (S.s a • a) = -r a := dc.injective (neg.trans (map_neg dc (r a)).symm)
  have sign : completedPull (ρ (S.s a)).asIso.hom inh (r a) = -r a := by
    have eq : pointPull (ρ (S.s a)).asIso.hom inh (w (α a)) = w (α (S.s a • a)) := by
      apply IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField
      rw [← genericPull_point _ inh, hgen, hgen, hτ, S.inv, ha]
    rw [← flip]
    unfold r
    rw [completedPull, FormalMap.pull_affine, eq]
  refine ⟨e, a, hn, hs, w, ⟨hgen, hne, flip, irr, (MulEquiv.irreducible_iff dc).mp
    (parameter_of_order ho'), fun b hb hb' => (isUnit_map_iff dc _).mp (unit b hb hb'), sign, ?_⟩,
    fun w' h' => RingHom.ext fun b => IsFractionRing.injective _ _ ((h'.1 b).trans (hgen b).symm)⟩
  intro t ht
  obtain ⟨_, _, _, _, lift⟩ := geometric_parameters π f hdim ρ hf orbit y hx t ht
  obtain ⟨_, u, C, hu, _, sq, hneg, unique⟩ := lift (S.s a) hn hs
  exact ⟨u, hu, sq, hneg, fun z hz => ⟨unique z hz, odd_unit C (r a) irr sign z hz⟩⟩

end Liu1912.Cartan
