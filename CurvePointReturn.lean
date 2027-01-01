module

public import CurveGenericArrow
public import CurveQuotientStalk

/-! Recover the completed chart from a point of the regular cover.
Only its projection and its conjugate are prescribed. The special
point, stabilizer, parameter and completed pullback are recovered. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CurveSpec CurveGlobal Quadratic

variable {X Y V : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] (f : Y ⟶ X) [AlgebraicGeometry.Surjective f]
    [AlgebraicGeometry.IsFinite f] (hdim : topologicalKrullDim X = 1)
    {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    (he : EtaleOrbit f ρ)
    (x : X) (d : completedAt x ≃+* O)

include π hdim hf he in
omit [IsLocallyNoetherian Y] in
theorem over_generic (j : space L ⟶ Y)
    (hj : j ≫ f = CurveSpec.base K L ≫ basePoint d) :
    ∃! b : Y.functionField →+* L, fieldPoint b = j := by
  let z : space L := IsLocalRing.closedPoint L
  have hy : f (j z) = genericPoint X := by
    rw [← Scheme.Hom.comp_apply, hj, basePoint, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      puncturedDisc_apply]
  obtain ⟨g, h⟩ := CurveQuotient.same_fibre ρ f hf π hdim he (j z) (genericPoint Y)
    ((generic_image f).trans hy.symm)
  exact fieldPoint_of_generic j (h.symm.trans (generic_image (ρ g).asIso.hom))

variable [Smooth (f ≫ π)] [IsSeparated (f ≫ π)] (hx : IsClosed {x}) (hd : ComplexDisc π x d)
    (t : completedAt x) (ht : d t = PowerSeries.X) (s : G) (hn : s ≠ 1)
    {U : X.Opens} (p : V ⟶ U.toScheme) (i : V ⟶ Y) [IsOpenImmersion i]
    (hi : i ≫ f = p ≫ U.ι)
    (a : V ⟶ V) (ha : i ≫ (ρ s).asIso.hom = a ≫ i)

include hdim hf he hx hd ht hn hi ha in
set_option maxHeartbeats 1500000 in
theorem recover_open_point (j : space L ⟶ V) :
    (j ≫ p ≫ U.ι = CurveSpec.base K L ≫ basePoint d ∧ j ≫ a = conjugation ≫ j) ↔
    ∃! y : Y, ∃ (hy : f y = x) (H : ∀ g, (ρ g).asIso.hom y = y ↔ g = 1 ∨ g = s),
      ∃! dc : completedAt y ≃+* O, ComplexDisc (f ≫ π) y dc ∧ j ≫ i = puncturedDisc dc ∧
        (∀ u, dc (completedPull f hy u) = discBaseChange (d u)) ∧
        (∀ z, dc (completedPull (ρ s).asIso.hom ((H s).mpr (.inr rfl)) z) = discTwist (dc z)) ∧
        ∃ u : completedAt y, Irreducible u ∧ dc u = PowerSeries.X ∧
          completedPull f hy t = u ^ 2 ∧
          completedPull (ρ s).asIso.hom ((H s).mpr (.inr rfl)) u = -u ∧
          ∀ w, completedPull f hy t = w ^ 2 → w = u ∨ w = -u := by
  constructor
  · rintro ⟨hp, hg⟩
    have h₁ : (j ≫ i) ≫ f = CurveSpec.base K L ≫ basePoint d := by
      rw [Category.assoc, hi, hp]
    obtain ⟨b, eb, _⟩ := over_generic π f hdim ρ hf he x d (j ≫ i) h₁
    have hq : QuadraticPoint f ρ x d b s := by
      rw [quadraticPoint_iff_arrows, eb]
      exact ⟨h₁, by rw [Category.assoc, ha, ← Category.assoc, hg, Category.assoc]⟩
    have heq (y : Y) (dc : completedAt y ≃+* O) :
        expansion dc = b ↔ j ≫ i = puncturedDisc dc := by
      rw [← eb, puncturedDisc_generic]
      change expansion dc = b ↔ fieldPoint b = fieldPoint (expansion dc)
      rw [fieldPoint_injective.eq_iff, eq_comm]
    simp only [← heq]
    exact (quadratic_point_iff π f ρ x d b s hdim hf he hx hd hn t ht).mp hq
  · rintro ⟨y, ⟨hy, H, dc, ⟨_, ej, h₁, h₂, _⟩, _⟩, _⟩
    constructor
    · rw [← hi, ← Category.assoc, ej, basePoint_pull]
      exact puncturedDisc_map f hy d dc discBaseChange h₁ baseChange coe_discBaseChange
    · rw [← cancel_mono i, Category.assoc, ← ha, ← Category.assoc, ej, Category.assoc, ej]
      exact puncturedDisc_map _ ((H s).mpr (.inr rfl)) dc dc discTwist.toRingHom h₂
        twistEquiv.toRingHom coe_discTwist

end Liu1912.CurveScheme
