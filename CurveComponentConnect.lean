module

public import CurveComponent

/-! Descent of connectedness along the auxiliary diagram cover.
Only the regular open is used here. The auxiliary projection takes open
sets to open sets, so two components would meet over a closed point in
the auxiliary curve. The deck transformation between the two points then
lies in the kernel of the diagram action. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {X V Z : Scheme.{0}} {G Δ : Type} [Group G] [Group Δ]
  (τ : G →* Aut V) (A : V.Opens)
  (hc : _root_.IsConnected (A : Set V)) (ha : IsClosed (A : Set V))
  {U : X.Opens} (p : V ⟶ U.toScheme) [Etale p]
  (tor : ∀ y : V, IsClosed {p y} → ∀ z : V, p z = p y → ∃! g, (τ g).asIso.hom y = z)
  (δ : G →* Δ)
  (q : Z ⟶ X) [AlgebraicGeometry.IsFinite q] [Etale q]
  (σ : Δ →* Aut Z)
  (free : ∀ z : Z, IsClosed {q z} → ∀ d, (σ d).asIso.hom z = z → d = 1)
  (j : V ⟶ Z) (hj : j ≫ q = p ≫ U.ι)
  (move : ∀ g, (τ g).asIso.hom ≫ j = j ≫ (σ (δ g)).asIso.hom)

include hc ha tor free hj move in
theorem connected_of_diagram_kernel [PreirreducibleSpace Z] [JacobsonSpace Z]
    (hker : ∀ g, δ g = 1 → g ∈ openStabilizer τ A) :
    (A : Set V) = Set.univ ∧ ConnectedSpace V ∧ openStabilizer τ A = ⊤ := by
  have : Etale (j ≫ q) := by rw [hj]; infer_instance
  have := Etale.of_comp j q
  have he : (A : Set V) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    by_contra hv
    have h₁ := j.isOpenMap _ A.isOpen
    have h₂ := j.isOpenMap _ ha.isOpen_compl
    have hn := (h₂.dense ((show ((A : Set V)ᶜ).Nonempty from ⟨v, hv⟩).image j)).inter_open_nonempty
      _ h₁ (hc.nonempty.image j)
    obtain ⟨z, ⟨⟨a, ha', ea⟩, ⟨b, hb', eb⟩⟩, hcl⟩ :=
      nonempty_inter_closedPoints hn (h₁.inter h₂).isLocallyClosed
    have hq : IsClosed {q z} := by
      simpa only [Set.image_singleton] using q.isClosedMap _ (show IsClosed {z} from hcl)
    have base (w : V) (e : j w = z) : U.ι (p w) = q z := by
      rw [← Scheme.Hom.comp_apply, ← hj, Scheme.Hom.comp_apply, e]
    have hp : IsClosed {p a} := by
      have e : U.ι ⁻¹' {q z} = {p a} := by
        ext u
        exact (show U.ι u = q z ↔ u = p a by
          rw [← base a ea]; exact U.ι.isOpenEmbedding.injective.eq_iff)
      rw [← e]
      exact hq.preimage U.ι.continuous
    obtain ⟨g, hg, _⟩ := tor a hp b
      (U.ι.isOpenEmbedding.injective ((base b eb).trans (base a ea).symm))
    have hd : δ g = 1 := free z hq _ (by
      rw [← ea, ← Scheme.Hom.comp_apply, ← move, Scheme.Hom.comp_apply, hg, eb, ea])
    exact hb' (hg ▸ (hker g hd a).mpr ha')
  refine ⟨he, connectedSpace_iff_univ.mpr (he ▸ hc), top_unique ?_⟩
  intro g _ v
  change (τ g).asIso.hom v ∈ (A : Set V) ↔ v ∈ (A : Set V)
  rw [he]
  exact iff_of_true trivial trivial

variable (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π]
  (hdim : topologicalKrullDim X ≤ 1) [ConnectedSpace Z]
  {l : ℕ} (simple : Fin l → G)
  (hker : ∀ g, δ g = 1 → g ∈ Subgroup.closure (Set.range simple))

include π hdim hc ha tor hker free hj move in
theorem connected_of_component_generators
    (roots : ∀ k, simple k ∈ openStabilizer τ A) :
    (A : Set V) = Set.univ ∧ ConnectedSpace V ∧ openStabilizer τ A = ⊤ := by
  have : CompactSpace Z := (quasiCompact_iff_compactSpace (q ≫ π)).mp inferInstance
  have := integral_of_smooth_connected (q ≫ π) (dimension_of_quasi_finite q hdim)
  have := LocallyOfFiniteType.jacobsonSpace (q ≫ π)
  have hw : Subgroup.closure (Set.range simple) ≤ openStabilizer τ A := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨k, rfl⟩
    exact roots k
  exact connected_of_diagram_kernel τ A hc ha p tor δ q σ free j hj move
    fun g hg => hw (hker g hg)

end Liu1912.CurveScheme
