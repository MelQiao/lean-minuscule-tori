module

public import CurveHitCenters
public import CurveOpenConstruction

/-! From a characteristic written in the W quotient of Set-up 19.1(c)
to the full source comparison of Proposition 19.13, Step 2.
The open, the cover by pairs, its action and its smooth proper
model are now constructed. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory Limits CurveScheme
open TopologicalSpace

theorem covers {X : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} (F : DifferentialAtlas π)
    [CompactSpace X] (x : X) : ∃ i, x ∈ F.U i := by
  obtain ⟨y, hy, hc⟩ := isClosed_closure.exists_closed_singleton
    (Set.singleton_nonempty x).closure
  exact ⟨⟨y, hc⟩, (specializes_iff_mem_closure.mpr hy).mem_open
    (F.U ⟨y, hc⟩).isOpen (F.mem ⟨y, hc⟩)⟩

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

def GeometricSource (hdim : topologicalKrullDim X = 1)
    (tor : ∀ z : Z, IsClosed {d z} → ∀ w : Z, d w = d z →
      ∃! g : Δ, (σ g).asIso.hom z = w) : Prop :=
  letI : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from π]
    infer_instance
  letI := compactSpace_of_universallyClosed π
  letI := integral_of_smooth_connected π hdim.le
  letI := Finite.of_injective _ (perm_faithful B ι)
  let cov := covers F
  ∃! D : Discriminant H,
    Nonempty D.regular ∧
    AlgebraicGeometry.IsFinite (H.data.proj cov) ∧
    ((D.centers hs).family cov tor).fibreProducts ∧
    FromPairs η B ι π (H.data.p cov D.regular) (H.action.τ cov D.regular)
      (H.action.τ_over cov D.regular) (H.action.auxiliary cov D.regular tor)
      ((D.centers hs).family cov tor) c h hdim tor

include hg hl diagram_step path in
set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
theorem source_of_characteristic :
    GeometricSource B ι H hs c h hdim tor := by
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from π]
    infer_instance
  have := compactSpace_of_universallyClosed π
  have := integral_of_smooth_connected π hdim.le
  have := Finite.of_injective _ (perm_faithful B ι)
  let cov := covers F
  have : CompactSpace Z := compactSpace_of_universallyClosed (d ≫ π)
  have := integral_of_smooth_connected (d ≫ π) (dimension_of_quasi_finite d hdim.le)
  obtain ⟨D⟩ := H.has_discriminant hdim tor
  obtain ⟨x, -, hx⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := X))
  have hn := D.nonempty hs ⟨x, hx⟩
  have hp := H.coordinates.finite_open cov D.regular
  have prod := (D.centers hs).fibreProducts cov tor
  refine ⟨D, ⟨hn, H.coordinates.finite cov, prod, ?_⟩, fun D' _ => H.discriminant_unique D' D⟩
  exact source_of_open_pairs η B ι π hdim _ _ _ tor _ _ prod hg c h hl diagram_step path

end Liu1912.Cartan.Based.PairGlue
