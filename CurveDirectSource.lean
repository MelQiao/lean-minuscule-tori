module

public import CurveDirectCover

/-! Read the source construction on a single normalization, with
the actual base, branch and point quantifiers. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory Limits CurveScheme
open TopologicalSpace
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {F : DifferentialAtlas π}
    [Fintype R] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem]
    [Finite Δ] (B : P.Base) {r : ℕ} (ι : Fin r ≃ B.support)
    [Smooth π] [IsProper π] [ConnectedSpace X] (hdim : topologicalKrullDim X = 1)
    [AlgebraicGeometry.IsFinite d] [AlgebraicGeometry.Surjective d]
    [ConnectedSpace Z] [Etale d]
    (tor : ∀ z : Z, IsClosed {d z} → ∀ w : Z, d w = d z →
      ∃! g : Δ, (σ g).asIso.hom z = w)
    (H : Section η π d σ deck F) (hs : H.simple)
    {n : ℕ} [NeZero n] {m : ℤ} {T : Table n r m} (c : Xmin.Numbered B ι T)
    (h : T.Checked)

def DirectSource (hdim : topologicalKrullDim X = 1)
    (tor : ∀ z : Z, IsClosed {d z} → ∀ w : Z, d w = d z →
      ∃! g : Δ, (σ g).asIso.hom z = w) : Prop :=
  letI : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from π]
    infer_instance
  letI := compactSpace_of_universallyClosed π
  letI := integral_of_smooth_connected π hdim.le
  letI := Finite.of_injective _ (perm_faithful B ι)
  letI : CompactSpace Z := compactSpace_of_universallyClosed (d ≫ π)
  letI := integral_of_smooth_connected (d ≫ π) (dimension_of_quasi_finite d hdim.le)
  letI := Xmin.labelAction η c h
  letI := indices η
  letI := action (symmetries η)
  letI := finite_group η B ι
  let cov := covers F
  ∃! D : Discriminant H,
    Nonempty D.regular ∧
    AlgebraicGeometry.IsFinite (H.data.proj cov) ∧
    ((D.centers hs).family cov tor).fibreProducts ∧
    (∀ x (hx : IsClosed {x}), x ∈ D.regular ↔
      IsUnit (X.presheaf.germ _ x (F.mem ⟨x, hx⟩) (D.coeff ⟨x, hx⟩))) ∧
    (∃ x : X, IsClosed {x} ∧ x ∈ D.regular) ∧
    (∃ x : X, IsClosed {x} ∧ x ∉ D.regular) ∧
    (∀ g j, Xmin.labels c h (g • j) = symmetries η g • Xmin.labels c h j) ∧
    (∀ j t, walls (embed η) B ι j • t = T.s j t) ∧
    let V := H.data.V cov D.regular
    let p := H.data.p cov D.regular
    let τ := H.action.τ cov D.regular
    let E := H.action.auxiliary cov D.regular tor
    let C := (D.centers hs).family cov tor
    ∃ (_ : MulAction.IsPretransitive (GroupOf η) (Fin n))
      (_ : AlgebraicGeometry.IsFinite p) (_ : Nonempty V) (_ : Etale p),
      AlgebraicGeometry.Surjective p ∧
      IsIso (Limits.Sigma.desc (f := fun _ : GroupOf η => V)
        (deckGraph p τ (H.action.τ_over cov D.regular))) ∧
      (∀ y : V, IsClosed {p y} → ∀ z : V, p z = p y → ∃! g, (τ g).asIso.hom y = z) ∧
      letI := (regular_noetherian π hdim p).2.2
      DirectCover π p τ (C.family.atlas hdim tor) E
        (roots (embed η) B ι (mirror_index η)) T hdim

theorem GeometricSource.direct (cert : GeometricSource B ι H hs c h hdim tor) :
    DirectSource B ι H hs c h hdim tor := by
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from π]
    infer_instance
  have := compactSpace_of_universallyClosed π
  have := integral_of_smooth_connected π hdim.le
  have : CompactSpace Z := compactSpace_of_universallyClosed (d ≫ π)
  have := integral_of_smooth_connected (d ≫ π) (dimension_of_quasi_finite d hdim.le)
  have := Finite.of_injective _ (perm_faithful B ι)
  let cov := covers F
  let _ := Xmin.labelAction η c h
  let _ := indices η
  let _ := action (symmetries η)
  have := finite_group η B ι
  obtain ⟨D, ⟨ne, finite, prod, Y, f, i, oi, sm, pr, den, sq, fin, comp⟩, _⟩ := cert
  obtain ⟨lab, act, trans, br, fp, sur, graph, orbit, nv, et, _, chosen⟩ := comp
  have := LocallyOfFiniteType.jacobsonSpace π
  obtain ⟨x₀, hx₀, hc₀⟩ := nonempty_inter_closedPoints (Z := (D.regular : Set X))
    (by simpa using ne) D.regular.isOpen.isLocallyClosed
  refine ⟨D, ⟨ne, finite, prod, fun x hx => D.regular_iff ⟨x, hx⟩ (F.mem ⟨x, hx⟩),
    ⟨x₀, hc₀, hx₀⟩, br, lab, act, trans, fp, nv, et, sur, graph, orbit, ?_⟩, fun D' _ => H.discriminant_unique D' D⟩
  exact direct_of_chosen π hdim _ _ _ _ _ T (onto η) tor (f ≫ π) i den chosen

end Liu1912.Cartan.Based.PairGlue
