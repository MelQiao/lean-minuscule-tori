module

public import CurveRegularPairs
public import CurveTorsorGraph
public import CurveCanonicalPower
public import CurveAtlasEquiv
public import CurveMinPinned
public import CurveDiagramEdges
public import CurveChosenSource

/-! Construction 19.3(1–2) to the local source in Proposition 19.13.
The minuscule action below is constructed, including the diagram action.
There are no inputs for étaleness of the pair scheme, transitivity,
connectedness of the model, branch existence, inertia or coordinates. -/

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
    {X Y V Z : Scheme.{0}} (πY : Y ⟶ Spec (.of ℂ)) [Smooth πY] [IsProper πY]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
    (hdim : topologicalKrullDim X = 1) {U : X.Opens}
    (p : V ⟶ U.toScheme) [Nonempty U]
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
    (hp : p ≫ U.ι ≫ π = i ≫ πY)
    (τ : GroupOf η →* Aut V) (hτ : ∀ g, (τ g).asIso.hom ≫ p = p)
    {d₀ : Z ⟶ X} [AlgebraicGeometry.IsFinite d₀] [AlgebraicGeometry.Surjective d₀]
    [ConnectedSpace Z] [Etale d₀] {σ : Δ →* Aut Z}
    (auxTor : ∀ z : Z, IsClosed {d₀ z} → ∀ w : Z, d₀ w = d₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w)
    (E : Auxiliary (p ≫ U.ι) τ (diagram η) d₀ σ)
    (H : CanonicalFamily η π (deck_over p τ hτ) E U)
    (hpairs : H.fibreProducts) (hg : ∃ A : DifferentialAtlas π, 2 ≤ A.genus)
    {n : ℕ} [NeZero n] {m : ℤ} {T : Table n r m} (c : Xmin.Numbered B ι T)
    (h : T.Checked) (hl : T.LocalData)
    (diagram_step : ∃ δ, ∀ j, (η δ).indexEquiv (ι j).val = (ι (T.perm j)).val)
    {o : Fin r} {l : Fin r → ℕ} (path : EdgePaths T o l)

set_option maxHeartbeats 1600000 in
def SourceComparison (hdim : topologicalKrullDim X = 1)
    (auxTor : ∀ z : Z, IsClosed {d₀ z} → ∀ w : Z, d₀ w = d₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w) : Prop :=
  letI := Xmin.labelAction η c h
  letI : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from π]
    infer_instance
  letI := (curves πY π hdim i d₀).1
  letI := (curves πY π hdim i d₀).2.1
  letI := (curves πY π hdim i d₀).2.2
  letI := indices η
  letI := action (symmetries η)
  letI := finite_group η B ι
  (∀ g j, Xmin.labels c h (g • j) = symmetries η g • Xmin.labels c h j) ∧
  (∀ j t, walls (embed η) B ι j • t = T.s j t) ∧
  MulAction.IsPretransitive (GroupOf η) (Fin n) ∧
  (∃ x : X, IsClosed {x} ∧ x ∉ U) ∧
  AlgebraicGeometry.IsFinite p ∧ AlgebraicGeometry.Surjective p ∧
  IsIso (Limits.Sigma.desc (f := fun _ : GroupOf η => V) (deckGraph p τ hτ)) ∧
  (∀ y : V, IsClosed {p y} → ∀ z : V, p z = p y → ∃! g, (τ g).asIso.hom y = z) ∧
  ∃ (_ : Nonempty V) (_ : Etale p),
    (∀ x hx a b, deckMap σ (stable_preimage σ d₀ E.deck (H.pair x hx).U) a
        ((H.pair x hx).h b) = (H.pair x hx).h (onW (η a⁻¹) b)) ∧
    Chosen πY π p i τ (H.family.atlas hdim auxTor) E
      (roots (embed η) B ι (mirror_index η)) hdim T

include hi hp hpairs hg hl diagram_step path in
set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
theorem source_of_construction :
    SourceComparison η B ι πY π p i τ hτ E H c h hdim auxTor := by
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from π]
    infer_instance
  have : LocallyOfFiniteType (p ≫ U.ι ≫ π) := by rw [hp]; infer_instance
  obtain ⟨fin, et, tor⟩ := H.cover η B ι π p τ hτ auxTor E hpairs
  have hv := H.nonempty η B ι π p τ hτ E hpairs
  have : Nonempty R := ⟨(ι o).val⟩
  obtain ⟨_, _, _⟩ := curves πY π hdim i d₀
  have := U.ι.isOpenEmbedding.preirreducibleSpace
  have : IsDominant p := ⟨p.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have sur : AlgebraicGeometry.Surjective p := inferInstance
  obtain ⟨x, hx, hu⟩ := H.branch (H.differentials.genus_ge_two_of_proper hg)
  let _ := Xmin.labelAction η c h
  let _ := indices η
  let _ := action (symmetries η)
  have := finite_group η B ι
  have tr := Xmin.transitive η c h diagram_step
  refine ⟨Xmin.equivariant η c h, Xmin.acts η c h, tr, ⟨x, hx, hu⟩, fin, sur,
    deckGraph_isIso p τ hτ (U.ι ≫ π) tor, tor, hv, et,
    fun w hw => (H.pair w hw).characteristic_move, ?_⟩
  have real := source_of_pairs η B ι πY π hdim p i hi hp τ hτ tor auxTor E H.family hl
    (Xmin.acts η c h) (Xmin.outer η c h diagram_step) x hx hu
  exact Realized.choose πY π hdim p i hi τ _ E _ (onto η) auxTor (kernel η B ι)
    (conjugate_in_weyl (embed η) B ι (to_edges T B ι c path)) real

end Liu1912.Cartan.Based
