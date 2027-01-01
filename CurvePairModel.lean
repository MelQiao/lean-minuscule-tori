module

public import CurveNormalConnected
public import CurveConstruction

/-! Recover the smooth proper model from the open pair scheme.
First normalize a component. Only after proving connectedness
do we normalize the entire open scheme. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

variable {P} {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
variable [Fintype R] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem]
    [Finite Δ] (B : P.Base) {r : ℕ} (ι : Fin r ≃ B.support)
    {X V Z : Scheme.{0}}
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
    (hdim : topologicalKrullDim X = 1) {U : X.Opens}
    (p : V ⟶ U.toScheme) [Nonempty U]
    [LocallyOfFiniteType (p ≫ U.ι ≫ π)]
    (τ : GroupOf η →* Aut V) (hτ : ∀ g, (τ g).asIso.hom ≫ p = p)
    {d₀ : Z ⟶ X} [AlgebraicGeometry.IsFinite d₀] [AlgebraicGeometry.Surjective d₀]
    [ConnectedSpace Z] [Etale d₀] {σ : Δ →* Aut Z}
    (auxTor : ∀ z : Z, IsClosed {d₀ z} → ∀ w : Z, d₀ w = d₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w)
    (E : Auxiliary (p ≫ U.ι) τ (diagram η) d₀ σ)
    (H : CanonicalFamily η π (deck_over p τ hτ) E U)
    (hpairs : H.fibreProducts) (hg : ∃ A : DifferentialAtlas π, 2 ≤ A.genus)

include B ι hdim auxTor hpairs hg in
set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
omit [P.IsRootSystem] in
theorem compactify_pairs [Nonempty R] :
    ConnectedSpace V ∧
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X) (i : V ⟶ Y),
      IsOpenImmersion i ∧ DenseRange i ∧ i ≫ f = p ≫ U.ι ∧
      AlgebraicGeometry.IsFinite f ∧ Smooth (f ≫ π) ∧ IsProper (f ≫ π) := by
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from π]
    infer_instance
  obtain ⟨_, _, tor⟩ := H.cover η B ι π p τ hτ auxTor E hpairs
  have nv := H.nonempty η B ι π p τ hτ E hpairs
  obtain ⟨_, _, _⟩ := regular_noetherian π hdim p
  have : CompactSpace Z := compactSpace_of_universallyClosed (d₀ ≫ π)
  have := integral_of_smooth_connected (d₀ ≫ π) (dimension_of_quasi_finite d₀ hdim.le)
  obtain ⟨x, hx, hu⟩ := H.branch (H.differentials.genus_ge_two_of_proper hg)
  let _ := indices η
  let _ := action (symmetries η)
  have := finite_group η B ι
  have := integral η
  have hk (g : GroupOf η) (hm : diagram η g = 1) :
      g ∈ Subgroup.closure (Set.range (walls (embed η) B ι)) := by
    rw [← kernel]
    exact hm
  have op (b : R) : mirror (embed η) (mirror (embed η) b • b) = mirror (embed η) b := by
    rw [mirror_index η, mirror_opposite]
  have cont := connected_by_normalization π hdim p τ hτ tor (H.family.atlas hdim auxTor)
    (disc_product η) E (roots (embed η) B ι (mirror_index η)) hk (equivariant η)
    (linear_equations (P := P)) op (fun j => ⟨(ι j).val, rfl⟩) (Classical.arbitrary V) x hx hu
  exact ⟨cont, compactify π hdim p⟩

end Liu1912.Cartan.Based
