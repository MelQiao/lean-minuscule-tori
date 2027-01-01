module

public import CurveGaloisPoint
public import CurveQuotientStalk

/-! Construction 19.3(2) and (3). Read a labelled point at the generic
fibre of the actual quotient. Equivariance of its cocharacter, together
with a faithful action on labels, detects the deck transformation. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CurveQuotient Quadratic

variable {X Y Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]

theorem generic_triangle [AlgebraicGeometry.IsIntegral Z] (r : Y ⟶ Z) (l : Z ⟶ X)
    (f : Y ⟶ X) [AlgebraicGeometry.Surjective r] [AlgebraicGeometry.Surjective l]
    [AlgebraicGeometry.Surjective f] (e : r ≫ l = f) :
    (genericPull r).comp (genericPull l) = genericPull f := by
  apply CommRingCat.hom_ext_iff.mp
  apply Spec.map_injective
  rw [← cancel_mono (X.fromSpecStalk (genericPoint X))]
  change Spec.map (CommRingCat.ofHom (genericPull l) ≫
    CommRingCat.ofHom (genericPull r)) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, spec_generic l, ← Category.assoc,
    spec_generic, Category.assoc, e]
  exact (spec_generic f).symm

variable {G I : Type} [Group G] [Finite G] [Finite I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : G →* Aut Y) (f : Y ⟶ X)
    [AlgebraicGeometry.IsFinite f] (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    [AlgebraicGeometry.IsIntegral (quotient ρ f hf I)] {Ω : Type} [Field Ω]
    (v : Y.functionField →+* Ω)

local notation "Q" => (quotient ρ f hf I)

/-- The point of the middle curve with the specified label. -/
def generic_label (i : I) : (Q).functionField →+* Ω :=
  have := label_surjective ρ f hf i
  v.comp (genericPull (label ρ f hf i))

omit [AlgebraicGeometry.IsIntegral X] in
theorem generic_label_move (g : G) (i : I) :
    generic_label ρ f hf (v.comp (genericPull (ρ g).asIso.hom)) (g • i) =
      generic_label ρ f hf v i := by
  have := label_surjective ρ f hf i
  have := label_surjective ρ f hf (g • i)
  have e := generic_triangle _ _ _ (label_deck ρ f hf g i)
  exact congrArg (v.comp ·) e

variable [Algebra K Ω] {M : Type} [MulAction (Ω ≃ₐ[K] Ω) M] (χ : I → M)

/-- Galois equivariance on the labelled geometric generic fibre only.
The hypothesis concerns equality of points of the quotient, hence does
not prescribe a permutation or a deck transformation in advance. -/
def LabelEquivariant : Prop :=
  ∀ (γ : Ω ≃ₐ[K] Ω) (i j : I),
    (∀ z, γ (generic_label ρ f hf v i z) = generic_label ρ f hf v j z) →
    γ • χ i = χ j

variable [FaithfulSMul G I] [AlgebraicGeometry.Surjective f]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] (hdim : topologicalKrullDim X = 1)
    (he : EtaleOrbit f ρ) (hi : Function.Injective χ) (hχ : LabelEquivariant ρ f hf v χ)

include π hdim he hi hχ in
theorem label_detects_deck (γ : Ω ≃ₐ[K] Ω)
    (hγ : ∀ z, γ (v (genericPull f z)) = v (genericPull f z))
    (s : G) (hs : ∀ i, γ • χ (s • i) = χ i) :
    ∀ z, γ (v z) = v (genericPull (ρ s).asIso.hom z) := by
  obtain ⟨g, hg, _⟩ := geometric_orbit π f hdim ρ hf he v (γ.toRingEquiv.toRingHom.comp v) hγ
  have h (i : I) : γ • χ (g • i) = χ i := by
    apply hχ
    intro z
    have := label_surjective ρ f hf (g • i)
    exact (hg (genericPull (label ρ f hf (g • i)) z)).trans
      (DFunLike.congr_fun (generic_label_move ρ f hf v g i) z)
  have eg : g = s := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := I)
    intro i
    exact hi (MulAction.injective γ ((h i).trans (hs i).symm))
  subst g
  exact hg

end Liu1912.CurveScheme
