module

public import CurveDirectSource

/-! Construction 19.3 allows any smooth projective model of the open
curve. Prescribe the model and the immersion first. The theorem
outputs the unique projection, with every comparison on that model. -/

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
    (hg : ∃ A : DifferentialAtlas π, 2 ≤ A.genus)
    {n : ℕ} [NeZero n] {m : ℤ} {T : Table n r m} (c : Xmin.Numbered B ι T)
    (h : T.Checked) (hl : T.LocalData)
    (diagram_step : ∃ δ, ∀ j, (η δ).indexEquiv (ι j).val = (ι (T.perm j)).val)
    {o : Fin r} {l : Fin r → ℕ} (path : EdgePaths T o l)

def OnEveryModel (hdim : topologicalKrullDim X = 1)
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
  ∀ D : Discriminant H,
    let V := H.data.V cov D.regular
    let p := H.data.p cov D.regular
    let τ := H.action.τ cov D.regular
    let E := H.action.auxiliary cov D.regular tor
    let C := (D.centers hs).family cov tor
    ∃ (_ : MulAction.IsPretransitive (GroupOf η) (Fin n))
      (_ : AlgebraicGeometry.IsFinite p) (_ : Nonempty V) (_ : Etale p),
      letI := (regular_noetherian π hdim p).2.2
      ∀ (Y : Scheme.{0}) (πY : Y ⟶ Spec (.of ℂ)) (_ : Smooth πY) (_ : IsProper πY)
        (i : V ⟶ Y) (_ : IsOpenImmersion i), DenseRange i → p ≫ D.regular.ι ≫ π = i ≫ πY →
        ∃! f : Y ⟶ X, i ≫ f = p ≫ D.regular.ι ∧ f ≫ π = πY ∧
          OnModel π p τ (C.family.atlas hdim tor) E
            (roots (embed η) B ι (mirror_index η)) T hdim f i

include hg hl diagram_step path in
theorem GeometricSource.on_every_model (cert : GeometricSource B ι H hs c h hdim tor) :
    OnEveryModel B ι H hs c h hdim tor := by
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
  intro D'
  have ee := H.discriminant_unique D' D
  subst D'
  have := (regular_noetherian π hdim (H.data.p cov D.regular)).2.2
  refine ⟨trans, fp, nv, et, ?_⟩
  intro W πW smW prW j oj hj eq
  have res := source_of_construction η B ι πW π hdim (H.data.p cov D.regular) j hj eq
    (H.action.τ cov D.regular) (H.action.τ_over cov D.regular) tor
    (H.action.auxiliary cov D.regular tor) ((D.centers hs).family cov tor) prod hg c h hl
    diagram_step path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, chosen'⟩ := res
  exact Chosen.on_model π hdim _ _ _ _ _ T (onto η) tor πW j hj chosen'

end Liu1912.Cartan.Based.PairGlue

