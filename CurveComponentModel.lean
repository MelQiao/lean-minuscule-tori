module

public import CurveComponentConnect
public import CurveFromOpen

/-! Work on a single component before proving connectedness of the whole
regular cover. No deck action or projection is assumed on the proper model. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {X Y V : Scheme.{0}} {G : Type} [Group G]
  (σ : Y ⟶ Spec (.of ℂ)) [Smooth σ] [IsProper σ]
  (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
  (hdim : topologicalKrullDim X = 1) (U : X.Opens)
  (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Etale p]
  (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
  (hp : p ≫ U.ι ≫ π = i ≫ σ)
  (τ : G →* Aut V) (hτ : ∀ g, (τ g).asIso.hom ≫ p = p)
  (tor : ∀ y : V, IsClosed {p y} → ∀ z : V, p z = p y → ∃! g, (τ g).asIso.hom y = z)

include σ in
theorem component_open_pair (a : V) (hdimY : topologicalKrullDim Y ≤ 1) :
    ∃ (A : V.Opens) (C : Y.Opens) (k : A.toScheme ⟶ C.toScheme),
      (A : Set V) = connectedComponent a ∧ (C : Set Y) = connectedComponent (i a) ∧
      IsOpenImmersion k ∧ DenseRange k ∧ k ≫ C.ι = A.ι ≫ i := by
  have : CompactSpace Y := (quasiCompact_iff_compactSpace σ).mp inferInstance
  have : AlgebraicGeometry.IsNoetherian Y := { LocallyOfFiniteType.isLocallyNoetherian σ with }
  let C : Y.Opens := ⟨connectedComponent (i a), component_isOpen _⟩
  let A := i ⁻¹ᵁ C
  have hC : IsClosed (C : Set Y) := isClosed_connectedComponent
  have hA : IsClosed (A : Set V) := hC.preimage i.continuous
  have : ConnectedSpace C.toScheme :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := i a))
  have : IsClosedImmersion C.ι :=
    .of_isPreimmersion _ (by rw [C.range_ι]; exact hC)
  have : CompactSpace C.toScheme := (quasiCompact_iff_compactSpace (C.ι ≫ σ)).mp inferInstance
  have := integral_of_smooth_connected (C.ι ≫ σ) (dimension_of_quasi_finite C.ι hdimY)
  have hsub : Set.range (A.ι ≫ i) ⊆ Set.range C.ι := by
    rw [C.range_ι]
    rintro _ ⟨x, rfl⟩
    exact x.property
  let k := IsOpenImmersion.lift C.ι (A.ι ≫ i) hsub
  have hk : k ≫ C.ι = A.ι ≫ i := IsOpenImmersion.lift_fac _ _ _
  have ha : a ∈ A := mem_connectedComponent
  have : Nonempty A.toScheme := ⟨⟨a, ha⟩⟩
  have := k.isOpenEmbedding.irreducibleSpace
  have hconn : _root_.IsConnected (A : Set V) := isConnected_iff_connectedSpace.mpr
    (inferInstanceAs (ConnectedSpace A.toScheme))
  have hcl : IsClopen (A : Set V) := ⟨hA, A.isOpen⟩
  refine ⟨A, C, k, (hconn.subset_connectedComponent ha).antisymm
    (hcl.connectedComponent_subset ha), rfl, inferInstance, ?_, hk⟩
  exact k.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)

include hdim hi hp hτ tor in
theorem component_model_of_open (a : V) :
    ∃ (A : V.Opens) (C : Y.Opens) (k : A.toScheme ⟶ C.toScheme)
      (μ : openStabilizer τ A →* Aut A.toScheme)
      (f : C.toScheme ⟶ X) (ρ : openStabilizer τ A →* Aut C.toScheme),
      (A : Set V) = connectedComponent a ∧ (C : Set Y) = connectedComponent (i a) ∧
      IsOpenImmersion k ∧ DenseRange k ∧ k ≫ C.ι = A.ι ≫ i ∧
      (∀ g, (μ g).asIso.hom ≫ A.ι = A.ι ≫ (τ g.val).asIso.hom) ∧
      topologicalKrullDim C.toScheme ≤ 1 ∧ k ≫ f = (A.ι ≫ p) ≫ U.ι ∧
      f ≫ π = C.ι ≫ σ ∧ Smooth (f ≫ π) ∧ IsProper (f ≫ π) ∧
      AlgebraicGeometry.IsFinite f ∧ AlgebraicGeometry.Surjective f ∧
      (∀ g, (ρ g).asIso.hom ≫ f = f) ∧
      (∀ g, k ≫ (ρ g).asIso.hom = (μ g).asIso.hom ≫ k) ∧ RegularPart f ρ U := by
  have := LocallyOfFiniteType.jacobsonSpace σ
  have := LocallyOfFiniteType.isLocallyNoetherian σ
  have hy := dimension_of_dense_open i hi (dimension_of_quasi_finite (p ≫ U.ι) hdim.le)
  obtain ⟨A, C, k, hA, hC, _, hden, hk⟩ := component_open_pair σ i a hy
  have hc : _root_.IsConnected (A : Set V) := hA.symm ▸ isConnected_connectedComponent
  have ha : IsClosed (A : Set V) := hA.symm ▸ isClosed_connectedComponent
  have : ConnectedSpace A.toScheme := isConnected_iff_connectedSpace.mp hc
  have : IsClosedImmersion A.ι := .of_isPreimmersion _ (by rw [A.range_ι]; exact ha)
  have : IsClosedImmersion C.ι := .of_isPreimmersion _
    (by rw [C.range_ι, hC]; exact isClosed_connectedComponent)
  obtain ⟨μ, eμ, hμ, act⟩ := component_torsor τ A p hτ tor hc ha
  have hp' : (A.ι ≫ p) ≫ U.ι ≫ π = k ≫ C.ι ≫ σ := by
    rw [Category.assoc, hp, ← Category.assoc k, hk, Category.assoc]
  obtain ⟨hC', f, ⟨hf, eq, hfin, hon, _, ρ, ⟨hρ, eρ, reg⟩, _⟩, _⟩ :=
    model_of_open (C.ι ≫ σ) π hdim U (A.ι ≫ p) k hden hp' μ hμ act
  exact ⟨A, C, k, μ, f, ρ, hA, hC, inferInstance, hden, hk, eμ, hC', hf, eq,
    by rw [eq]; infer_instance, by rw [eq]; infer_instance, hfin, hon, hρ, eρ, reg⟩

end Liu1912.CurveScheme
