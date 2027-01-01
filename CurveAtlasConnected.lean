module

public import CurveAtlasRoot
public import CurveComponentModel

/-! Connectedness for the branched case of Construction 19.3(1).
Only the auxiliary diagram curve must be connected in advance. One
closed point outside the regular locus supplies the zero used in the
ratio argument. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme

variable {X Y V : Scheme.{0}} {G : Type} [Group G] [Finite G]
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P] [MulSemiringAction G P]
    {R : Type} [Fintype R] [MulAction G R] {α : R → P} {d : D}
    (πY : Y ⟶ Spec (.of ℂ)) [Smooth πY] [IsProper πY]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
    (hdim : topologicalKrullDim X = 1) {U : X.Opens}
    (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Etale p]
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
    (hp : p ≫ U.ι ≫ π = i ≫ πY)
    (τ : G →* Aut V) (hτ : ∀ g, (τ g).asIso.hom ≫ p = p)
    (tor : ∀ y : V, IsClosed {p y} → ∀ z : V, p z = p y → ∃! g, (τ g).asIso.hom y = z)
    (L : Atlas (p ≫ U.ι) τ U d α) (hd : algebraMap D P d = ∏ b, α b)
    {Z : Scheme.{0}} {Δ : Type} [Group Δ] {δ : G →* Δ}
    {d₀ : Z ⟶ X} [AlgebraicGeometry.IsFinite d₀] {σ : Δ →* Aut Z}
    (E : Auxiliary (p ≫ U.ι) τ δ d₀ σ)
    {r : ℕ} {simple : Fin r → G} (S : Roots R simple)
    (hker : ∀ g, δ g = 1 → g ∈ Subgroup.closure (Set.range simple))
    (heq : ∀ (g : G) b, α (g • b) = g • α b) (hlin : equations S.relations α)
    [ConnectedSpace Z] [Etale d₀] [Algebra.IsIntegral D P]
    (opposite : ∀ b, S.s (S.s b • b) = S.s b)
    (basis : ∀ j, ∃ b, S.s b = simple j)

include hdim hi hp hτ tor L hd E hker heq hlin opposite basis in
set_option maxHeartbeats 2000000 in
theorem connected_of_atlas (a : V) (x : X) (hx : IsClosed {x}) (hu : x ∉ U) :
    ConnectedSpace V := by
  obtain ⟨A, C, k, μ, f, ρ, hA, _, _, hk, _, el, hC, hbase, _, _, _, _, _, hf, ek, reg⟩ :=
    component_model_of_open πY π hdim U p i hi hp τ hτ tor a
  have sq : k ≫ f = A.ι ≫ p ≫ U.ι := hbase.trans (Category.assoc _ _ _)
  have hc : _root_.IsConnected (A : Set V) := hA.symm ▸ isConnected_connectedComponent
  have ha : IsClosed (A : Set V) := hA.symm ▸ isClosed_connectedComponent
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hC
  have generators (j : Fin r) : simple j ∈ openStabilizer τ A := by
    obtain ⟨b, hb⟩ := basis j
    obtain ⟨_, _, _, _, g, eg, _, _⟩ :=
      L.reflection π hdim k A.ι hk f sq hd E S hker heq hlin hC opposite
        (openStabilizer τ A) ρ μ ek el hf reg x hx hu b
    rw [← hb, ← eg]
    exact g.property
  exact (connected_of_component_generators τ A hc ha p tor δ d₀ σ E.free E.map E.base E.move
    π hdim.le simple hker generators).2.1

end Liu1912.Cartan
