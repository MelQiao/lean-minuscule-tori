module

public import CurveMarkedModel

/-! Identify the finite projection with the extended projection
by uniqueness on the dense open. Keep all comparisons on that model. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveScheme.FixedBase
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
variable {X Y V : Scheme.{0}} {G : Type} [Group G] [Finite G]
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P] [MulSemiringAction G P]
    {R : Type} [Fintype R] [MulAction G R] {α : R → P} {d : D}
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
    (hdim : topologicalKrullDim X = 1) {U : X.Opens}
    (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Etale p]
    (τ : G →* Aut V)
    (A : Atlas (p ≫ U.ι) τ U d α)
    {Z : Scheme.{0}} {Δ : Type} [Group Δ] {δ : G →* Δ}
    {d₀ : Z ⟶ X} {σ : Δ →* Aut Z}
    (E : Auxiliary (p ≫ U.ι) τ δ d₀ σ)
    {r : ℕ} {simple : Fin r → G} (S : Roots R simple)
    {n : ℕ} [NeZero n] {m : ℤ} (T : Table n r m) [MulAction G (Fin n)]
    [MulAction.IsPretransitive G (Fin n)]

def DirectCover (hdim : topologicalKrullDim X = 1) : Prop :=
  ConnectedSpace V ∧ ∃ (Y : Scheme.{0}) (f : Y ⟶ X) (i : V ⟶ Y),
    OnModel π p τ A E S T hdim f i

variable [Finite Δ] [AlgebraicGeometry.IsIntegral Z] [AlgebraicGeometry.IsFinite d₀]
    [AlgebraicGeometry.Surjective d₀] [Etale d₀] (onto : Function.Surjective δ)
    (tor : ∀ z : Z, IsClosed {d₀ z} → ∀ w : Z, d₀ w = d₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w)
    (πY : Y ⟶ Spec (.of ℂ)) [Smooth πY] [IsProper πY]
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)

include hi onto tor in
theorem direct_of_chosen (h : Chosen πY π p i τ A E S hdim T) :
    DirectCover π p τ A E S T hdim := by
  obtain ⟨f, ⟨_, _, m⟩, _⟩ := Chosen.on_model π hdim p τ A E S T onto tor πY i hi h
  exact ⟨h.1, Y, f, i, m⟩

end Liu1912.Cartan

