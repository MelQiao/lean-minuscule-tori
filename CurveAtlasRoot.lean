module

public import CurveAuxiliary

/-! Every root occurs on one and the same proper component. Neither
connectedness of V nor any local inertia or parameter formula is
assumed. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme

variable {X Y V A : Scheme.{0}} {G : Type} [Group G]
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P] [MulSemiringAction G P]
    {q : V ⟶ X} {τ : G →* Aut V}
    {R : Type} [Fintype R] {α : R → P} {d : D} {U : X.Opens}
    (L : Atlas q τ U d α)
    [Algebra.IsIntegral D P] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] (hdim : topologicalKrullDim X = 1)
    (k : A ⟶ Y) [IsOpenImmersion k] (l : A ⟶ V) (hk : DenseRange k)
    (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f] (sq : k ≫ f = l ≫ q)
    [Smooth (f ≫ π)] (hd : algebraMap D P d = ∏ b, α b)
    {Z : Scheme.{0}} {Δ : Type} [Group Δ] {δ : G →* Δ}
    {d₀ : Z ⟶ X} [AlgebraicGeometry.IsFinite d₀] {σ : Δ →* Aut Z}
    (E : Auxiliary q τ δ d₀ σ)
    [Finite G] [MulAction G R]
    {r : ℕ} {simple : Fin r → G} (S : Roots R simple)
    (hker : ∀ g, δ g = 1 → g ∈ Subgroup.closure (Set.range simple))
    (heq : ∀ (g : G) b, α (g • b) = g • α b) (hlin : equations S.relations α)
    (hdimY : topologicalKrullDim Y ≤ 1)
    (opposite : ∀ b, S.s (S.s b • b) = S.s b)
    (H : Subgroup G) (ρ : H →* Aut Y) (μ : H →* Aut A)
    (ek : ∀ g, k ≫ (ρ g).asIso.hom = (μ g).asIso.hom ≫ k)
    (el : ∀ g, (μ g).asIso.hom ≫ l = l ≫ (τ g.val).asIso.hom)
    (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (reg : RegularPart f ρ U)

include L π hdim hk sq hd E hker heq hlin hdimY opposite ek el hf reg in
set_option maxHeartbeats 1400000 in
theorem Atlas.reflection (x : X) (hx : IsClosed {x}) (hu : x ∉ U) (c : R) :
    ∃ y : Y, IsClosed {f y} ∧ f y ∉ U ∧ inertiaSize ρ y = 2 ∧
      ∃ g : H, g.val = S.s c ∧ g ≠ 1 ∧ ExactInertia ρ y g := by
  obtain ⟨a, ha⟩ := generic_lift k hk
  obtain ⟨y, hy, hyu, b, hb, hz⟩ := L.root_zero π hdim k l ha f sq hd x hx hu c
  let F := L.frame (f y) hy
  have move (g : H) (t : P) : genericPull (ρ g).asIso.hom (read k l ha f sq F t) =
      read k l ha f sq F (g⁻¹ • t) :=
    read_move k l ha f sq F _ g.val _ (ek g) (el g).symm t
  have weyl (g : H) (hg : (ρ g).asIso.hom y = y) := hker g.val
    (E.kernel π hdim k l hk f sq hdimY H.subtype ρ μ ek el hf y hy g hg)
  exact ⟨y, hy, hyu, component_root f H ρ y F.base (read k l ha f sq F)
    (read_over k l ha f sq F) move π hdim hf reg.affine_orbit hy α heq d hd
    (L.parameter π hdim (f y) hy hyu) S hlin opposite weyl c b hb hz⟩

end Liu1912.Cartan
