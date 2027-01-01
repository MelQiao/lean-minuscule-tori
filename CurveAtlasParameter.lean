module

public import CurveRootParameter
public import CurveAtlasConnected

/-! Apply the comparison to the *original* projection to the Cartan.
The lift of the generic point of Y specifies which map on the regular
open is being extended to the closed stalk. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme

variable {X Y V : Scheme.{0}} {G : Type} [Group G]
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P] [MulSemiringAction G P]
    {q : V ⟶ X} {τ : G →* Aut V}
    {R : Type} [Fintype R] {α : R → P} {d : D} {U : X.Opens}
    (L : Atlas q τ U d α)
    [Algebra.IsIntegral D P] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] (hdim : topologicalKrullDim X = 1)
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
    (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f] (sq : i ≫ f = q)
    [Smooth (f ≫ π)] (hd : algebraMap D P d = ∏ b, α b)
    {Z : Scheme.{0}} {Δ : Type} [Group Δ] {δ : G →* Δ}
    {d₀ : Z ⟶ X} [AlgebraicGeometry.IsFinite d₀] {σ : Δ →* Aut Z}
    (E : Auxiliary q τ δ d₀ σ)
    [Finite G] [MulAction G R]
    {r : ℕ} {simple : Fin r → G} (S : Roots R simple)
    (hker : ∀ g, δ g = 1 → g ∈ Subgroup.closure (Set.range simple))
    (heq : ∀ (g : G) b, α (g • b) = g • α b) (hlin : equations S.relations α)
    (hdimY : topologicalKrullDim Y ≤ 1)
    (ρ : G →* Aut Y) (ei : ∀ g, i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i)
    (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (reg : RegularPart f ρ U)

def AtBranch (y : Y) (hx : IsClosed {f y}) : Prop :=
  ∃ (a : V) (h : i a = genericPoint Y),
    RootAt f ρ y (read i (𝟙 V) h f (sq.trans (Category.id_comp q).symm) (L.frame (f y) hx)) α S

include π hdim hi hd E hker heq hlin hdimY ei hf reg in
set_option maxHeartbeats 1400000 in
theorem Atlas.at_branch (y : Y) (hx : IsClosed {f y}) (hu : f y ∉ U) :
    AtBranch L i f sq S ρ y hx := by
  obtain ⟨a, ha⟩ := generic_lift i hi
  have square := sq.trans (Category.id_comp q).symm
  let F := L.frame (f y) hx
  have move (g : G) (b : P) : genericPull (ρ g).asIso.hom (read i (𝟙 V) ha f square F b) =
      read i (𝟙 V) ha f square F (g⁻¹ • b) :=
    read_move i (𝟙 V) ha f square F _ g _ (ei g) (by simp) b
  have weyl (g : G) (hg : (ρ g).asIso.hom y = y) := hker g
    (E.kernel π hdim i (𝟙 V) hi f square hdimY (MonoidHom.id G) ρ τ ei
      (fun b => by simp) hf y hx g hg)
  exact ⟨a, ha, root_parameter f ρ y F.base (read i (𝟙 V) ha f square F)
    (read_over i (𝟙 V) ha f square F) move π hdim hf reg.affine_orbit hx α heq d hd
    (L.parameter π hdim (f y) hx hu) S hlin weyl⟩

omit [Algebra.IsIntegral D P] [AlgebraicGeometry.IsFinite f] [Finite G] in
theorem AtBranch.inertia {y : Y} {hx : IsClosed {f y}} (h : AtBranch L i f sq S ρ y hx) :
    ∃ s : G, Table.IsReflection simple s ∧ ExactInertia ρ y s := by
  obtain ⟨_, _, _, b, _, hs, _⟩ := h
  exact ⟨S.s b, S.reflection b, hs⟩

end Liu1912.Cartan
