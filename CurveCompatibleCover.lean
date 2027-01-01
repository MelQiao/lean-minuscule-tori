module

public import CurveOverChoice

/-! Use the *same* cameral cover and coordinate over every prescribed
point of the auxiliary étale cover. The existence of points over a given
sheet is asserted separately in DirectCover. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme.FixedBase
open AlgebraicGeometry CategoryTheory CurveQuotient CurveSpec Quadratic
open IsLocalRing
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

variable {X Y V Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {π : X ⟶ Spec (.of ℂ)} [Smooth π] {f : Y ⟶ X}
    [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f] [Smooth (f ≫ π)]
    {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
    {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
    {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
    [MulAction.IsPretransitive G (Fin n)] {simple : Fin r → G}
    {U : X.Opens} {p : V ⟶ U.toScheme} {i : V ⟶ Y} [IsOpenImmersion i] {τ : G →* Aut V}
    {p₀ : Z ⟶ X} {aux : Y ⟶ Z} {proj : V ⟶ Z}

def OnDiagram (π : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π]
    (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
    (ρ : G →* Aut Y) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    (p : V ⟶ U.toScheme) (i : V ⟶ Y) (τ : G →* Aut V)
    (p₀ : Z ⟶ X) (aux : Y ⟶ Z) (proj : V ⟶ Z)
    (T : Table n r k) (simple : Fin r → G) (x : X) (t : completedAt x) : Prop :=
  ∃! d : completedAt x ≃+* O, ComplexDisc π x d ∧ d t = PowerSeries.X ∧
    ∀ (z : Z) (hz : p₀ z = x), ∃! dz : completedAt z ≃+* O, EtaleChoice π p₀ hz d dz ∧
      (∃! a : space O ⟶ Z, a ≫ p₀ = formalDisc d ∧ a (closedPoint O) = z) ∧
      ∀ (y : Y) (hy : f y = x) (ea : aux y = z),
        (x ∈ U → OrdinaryOver π f ρ hf p i aux proj n t d dz hy ea) ∧
        (x ∉ U → RamifiedOver π f ρ hf p i τ aux proj T simple t d dz hy ea)

variable [Nonempty V] [AlgebraicGeometry.IsIntegral Z]
    [AlgebraicGeometry.IsFinite p₀] [AlgebraicGeometry.Surjective p₀] [Etale p₀]
    {Δ : Type} [Group Δ] [Finite Δ] (σ : Δ →* Aut Z)
    (deck : ∀ g, (σ g).asIso.hom ≫ p₀ = p₀)
    (tor : ∀ z : Z, IsClosed {p₀ z} → ∀ w : Z, p₀ w = p₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w)

include deck tor in
theorem ForParameter.with_diagram {x : X} {t : completedAt x}
    (base : aux ≫ p₀ = f) (ep : i ≫ aux = proj) (hdim : topologicalKrullDim X = 1)
    (hi : i ≫ f = p ≫ U.ι) (hiτ : ∀ a, i ≫ (ρ a).asIso.hom = (τ a).asIso.hom ≫ i)
    (reg : RegularPart f ρ U) (hx : IsClosed {x})
    (H : ForParameter π f ρ hf p i τ T simple x t) :
    OnDiagram π f ρ hf p i τ p₀ aux proj T simple x t := by
  obtain ⟨d, ⟨hd, ht, _⟩, _⟩ := id H
  refine ⟨d, ⟨hd, ht, fun z hz => ?_⟩, fun d' e => e.1.unique hd e.2.1 ht⟩
  obtain ⟨dz, a, _⟩ := etale_choice σ deck tor hdim hx hz hd
  refine ⟨dz, ⟨a, a.unique_lift, fun y hy ea => ?_⟩, fun _ h => h.1.unique a⟩
  exact ⟨H.ordinary_over hy ea a base ep ht,
    H.ramified_over hy ea a base ep hdim hi hiτ ht reg hx⟩

end Liu1912.CurveScheme.FixedBase

