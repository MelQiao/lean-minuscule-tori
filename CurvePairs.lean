module

public import CurveTwistedAtlas
public import CurveAtlasSource

/-! Source comparison for the geometric data of Construction 19.3.
A finite étale regular cover with the two tautological projections
and a given smooth proper model suffice. No action on the model, local
inertia, root hyperplane, upper parameter or connectedness of V is
required. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct

section
variable {X Y V Z : Scheme.{0}} (πY : Y ⟶ Spec (.of ℂ)) [IsProper πY]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
    (hdim : topologicalKrullDim X = 1) (i : V ⟶ Y) [IsOpenImmersion i]
    (d₀ : Z ⟶ X) [AlgebraicGeometry.IsFinite d₀] [ConnectedSpace Z] [Etale d₀]

include πY π hdim i d₀ in
theorem curves : AlgebraicGeometry.IsIntegral X ∧ AlgebraicGeometry.IsIntegral Z ∧
    TopologicalSpace.NoetherianSpace V := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace π).mp inferInstance
  have : CompactSpace Z := (quasiCompact_iff_compactSpace (d₀ ≫ π)).mp inferInstance
  have : CompactSpace Y := (quasiCompact_iff_compactSpace πY).mp inferInstance
  have : AlgebraicGeometry.IsNoetherian Y := { LocallyOfFiniteType.isLocallyNoetherian πY with }
  exact ⟨integral_of_smooth_connected π hdim.le,
    integral_of_smooth_connected (d₀ ≫ π) (dimension_of_quasi_finite d₀ hdim.le),
    i.isOpenEmbedding.isInducing.noetherianSpace⟩
end

theorem deck_over {X V : Scheme.{0}} {G : Type} [Group G] {U : X.Opens}
    (p : V ⟶ U.toScheme) (τ : G →* Aut V) (h : ∀ g, (τ g).asIso.hom ≫ p = p)
    (g : G) : (τ g).asIso.hom ≫ p ≫ U.ι = p ≫ U.ι := by
  rw [← Category.assoc, h]

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

variable {P} {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
variable [Fintype R] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced]
    [Finite Δ] (B : P.Base) {r : ℕ} (ι : Fin r ≃ B.support)
    {X Y V Z : Scheme.{0}} (πY : Y ⟶ Spec (.of ℂ)) [Smooth πY] [IsProper πY]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
    (hdim : topologicalKrullDim X = 1) {U : X.Opens}
    (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Etale p] [Nonempty V]
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
    (hp : p ≫ U.ι ≫ π = i ≫ πY)
    (τ : GroupOf η →* Aut V) (hτ : ∀ g, (τ g).asIso.hom ≫ p = p)
    (tor : ∀ y : V, IsClosed {p y} → ∀ z : V, p z = p y → ∃! g, (τ g).asIso.hom y = z)
    {d₀ : Z ⟶ X} [AlgebraicGeometry.IsFinite d₀] [AlgebraicGeometry.Surjective d₀]
    [ConnectedSpace Z] [Etale d₀] {σ : Δ →* Aut Z}
    (auxTor : ∀ z : Z, IsClosed {d₀ z} → ∀ w : Z, d₀ w = d₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w)
    (E : Auxiliary (p ≫ U.ι) τ (diagram η) d₀ σ)
    (H : Family η π (deck_over p τ hτ) E U)
    {n : ℕ} [NeZero n] {m : ℤ} {T : Table n r m} [MulAction (GroupOf η) (Fin n)]
    (hl : T.LocalData) (acts : ∀ j t, walls (embed η) B ι j • t = T.s j t)
    (outer : ∃ g : GroupOf η, ∀ j, g • j = T.d j)

include hi hp tor H hl in
set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
theorem source_of_pairs (x : X) (hx : IsClosed {x}) (hu : x ∉ U) :
    letI := (curves πY π hdim i d₀).1
    letI := (curves πY π hdim i d₀).2.1
    letI := (curves πY π hdim i d₀).2.2
    letI := indices η
    letI := action (symmetries η)
    letI := finite_group η B ι
    letI := T.transitive (GroupOf η) (fun j => ⟨walls (embed η) B ι j, acts j⟩) outer
    Realized πY π p i τ (H.atlas hdim auxTor)
      (roots (embed η) B ι (mirror_index η)) hdim T := by
  obtain ⟨_, _, _⟩ := curves πY π hdim i d₀
  let _ := indices η
  let _ := action (symmetries η)
  have := finite_group η B ι
  have := integral η
  have hk (g : GroupOf η) (hg : diagram η g = 1) :
      g ∈ Subgroup.closure (Set.range (walls (embed η) B ι)) := by
    rw [← kernel]
    exact hg
  have op (b : R) : mirror (embed η) (mirror (embed η) b • b) = mirror (embed η) b := by
    rw [mirror_index η, mirror_opposite]
  exact source_of_atlas πY π hdim p i hi hp τ hτ tor (H.atlas hdim auxTor) (disc_product η)
    E (roots (embed η) B ι (mirror_index η)) hk (equivariant η) (linear_equations (P := P))
    hl acts outer op (fun j => ⟨(ι j).val, rfl⟩) (Classical.arbitrary V) x hx hu

end Liu1912.Cartan.Based
