module

public import CurveExpansionRigid
public import CurveSchemePoint

/-! Liu v3, Lemma 19.4(2) and Proposition 19.13. Exact comparison of
a generic quadratic point and the completed local geometry on the cover.
This is a converse to the construction of the punctured disc. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CurveGlobal Curve Quadratic

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (π : X ⟶ Spec (.of ℂ))
    (f : Y ⟶ X) [AlgebraicGeometry.Surjective f]
    {G : Type} [Group G] (ρ : G →* Aut Y)
    (x : X) (d : completedAt x ≃+* O) (b : Y.functionField →+* L) (s : G)

/-- Data on the generic fibre only. The conjugate point is obtained by
the actual geometric deck map. There is no point of the special fibre here. -/
def QuadraticPoint : Prop :=
  (∀ z, b (genericPull f z) = baseChange (expansion d z)) ∧
  ∀ z, b (genericPull (ρ s).asIso.hom z) = twist (b z)

theorem to_quadratic_point (y : Y) (hy : f y = x) (hs : (ρ s).asIso.hom y = y)
    (dc : completedAt y ≃+* O) (hc : ∀ a, dc (completedPull f hy a) = discBaseChange (d a))
    (hi : ∀ a, dc (completedPull (ρ s).asIso.hom hs a) = discTwist (dc a)) :
    QuadraticPoint f ρ x d (expansion dc) s := by
  constructor
  · exact expansion_pull f hy d dc baseChange
      (fun a => by rw [hc, coe_discBaseChange])
  · exact expansion_pull (ρ s).asIso.hom hs dc dc twistEquiv.toRingHom
      (fun a => by rw [hi, coe_discTwist]; rfl)

variable [Finite G] [AlgebraicGeometry.IsFinite f] [Smooth π] [Smooth (f ≫ π)]
    [IsSeparated (f ≫ π)] (hdim : topologicalKrullDim X = 1)
    (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (he : EtaleOrbit f ρ)
    (hx : IsClosed {x}) (hd : ComplexDisc π x d) (hn : s ≠ 1)

include hdim hf he hx hd hn in
set_option maxHeartbeats 1200000 in
theorem quadratic_point_iff (t : completedAt x) (ht : d t = PowerSeries.X) :
    QuadraticPoint f ρ x d b s ↔
    ∃! y : Y, ∃ (hy : f y = x) (H : ∀ g, (ρ g).asIso.hom y = y ↔ g = 1 ∨ g = s),
      ∃! dc : completedAt y ≃+* O, ComplexDisc (f ≫ π) y dc ∧ expansion dc = b ∧
        (∀ a, dc (completedPull f hy a) = discBaseChange (d a)) ∧
        (∀ z, dc (completedPull (ρ s).asIso.hom ((H s).mpr (.inr rfl)) z) = discTwist (dc z)) ∧
        ∃ u : completedAt y, Irreducible u ∧ dc u = PowerSeries.X ∧
          completedPull f hy t = u ^ 2 ∧
          completedPull (ρ s).asIso.hom ((H s).mpr (.inr rfl)) u = -u ∧
          ∀ w, completedPull f hy t = w ^ 2 → w = u ∨ w = -u := by
  constructor
  · rintro ⟨hp, hb⟩
    obtain ⟨y, hy, H, dc, hc, e⟩ :=
      specialize_point π f hdim ρ hf he x hx d hd b hp s hn hb
    have hs := (H s).mpr (.inr rfl)
    subst b
    have pull := completed_of_expansion f hy d dc discBaseChange baseChange coe_discBaseChange hp
    have act := completed_of_expansion (ρ s).asIso.hom hs dc dc discTwist.toRingHom
      twistEquiv.toRingHom coe_discTwist hb
    refine ⟨y, ⟨hy, H, dc, ⟨hc, rfl, pull, act, ?_⟩,
      fun e he' => expansion_injective y he'.2.1⟩, ?_⟩
    · subst x
      rw [completedPull_rfl] at pull ⊢
      exact (show BranchChart π f y t (ρ s).asIso.hom hs d dc from
        ⟨hd, hc, ht, pull, act⟩).square
    · rintro z ⟨_, _, w, ⟨hw, eq, _⟩, _⟩
      exact centre_unique (f ≫ π) hw hc eq
  · rintro ⟨y, ⟨hy, H, dc, ⟨_, rfl, hp, hb, _⟩, _⟩, _⟩
    exact to_quadratic_point f ρ x d s y hy ((H s).mpr (.inr rfl)) dc hp hb

end Liu1912.CurveScheme
