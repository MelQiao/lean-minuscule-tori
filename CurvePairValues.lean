module

public import CurvePairExtension

/-! Every polynomial in the extended Cartan vector is the pullback
of the tautological function on the finite pair scheme. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory CurveScheme CurveSpec Quadratic TensorProduct

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}
    {I : Type} {O : I → X.Opens} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {D : Data O d} {A : Deck D (σ.comp (diagram η)) (fun g => deck (diagram η g))}
    [AlgebraicGeometry.IsFinite d] (cov : ∀ x : X, ∃ i, x ∈ O i) {U : X.Opens}
    (tor : ∀ z : Z, IsClosed {d z} → ∀ w : Z, d w = d z →
      ∃! g : Δ, (σ g).asIso.hom z = w)

variable [Fintype R] [Module.Finite ℂ M] [Finite Δ] [Finite (GroupOf η)]
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth π]
    [AlgebraicGeometry.Surjective d] [Etale d] [Etale (D.q cov U)] [Nonempty (D.V cov U)]
    [TopologicalSpace.NoetherianSpace (D.V cov U)]
    (hdim : topologicalKrullDim X = 1)
    {C : Coordinates η π deck A} (K : Centers C U) {Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y] {i : D.V cov U ⟶ Y} [IsOpenImmersion i]
    {f : Y ⟶ X} [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
    [Smooth (f ≫ π)] (hi : DenseRange i) (sq : i ≫ f = D.q cov U)
    {j : Y ⟶ D.total cov} (e : i ≫ j = D.inclusion cov U) (b : j ≫ D.proj cov = f)
    {x : X} (hx : IsClosed {x}) {y : Y} (hy : f y = x)

include hi e b hy in
theorem Centers.values :
    letI := action (symmetries η)
    letI := (stalkConstants (f ≫ π) y).toAlgebra
    let k := K.idx x hx
    let hm : j y ∈ D.proj cov ⁻¹ᵁ k.S := by
      change D.proj cov (j y) ∈ k.S
      rw [← Scheme.Hom.comp_apply, b, hy]
      exact K.mem x hx
    let hz : (j ≫ D.aux cov) y ∈ d ⁻¹ᵁ k.S := by
      change d ((j ≫ D.aux cov) y) ∈ k.S
      rw [← Scheme.Hom.comp_apply, Category.assoc, D.aux_base, b, hy]
      exact K.mem x hx
    ∃! a : N ⊗[ℂ] (Y.presheaf.stalk y),
      Reads i f sq ((K.pair cov tor x hx).toFrame hdim tor) (cartanPoint P _ a).toRingHom ∧
      (∀ l : weylRing P, cartanPoint P _ a l.val = pointPull (j ≫ D.aux cov) rfl
        (Z.presheaf.germ _ _ hz (C.h k l))) ∧
      ∀ l : Functions M, cartanPoint P _ a l = pointPull j rfl
        ((D.total cov).presheaf.germ _ _ hm (D.coord cov k (C.t k l))) := by
  let _ := action (symmetries η)
  let _ := (stalkConstants (f ≫ π) y).toAlgebra
  let k := K.idx x hx
  let F := K.pair cov tor x hx
  have eq : i ≫ j ≫ D.aux cov = D.toZ cov U := by rw [← Category.assoc, e]
  have hz : d ((j ≫ D.aux cov) y) = x := by
    rw [← Scheme.Hom.comp_apply, Category.assoc, D.aux_base, b, hy]
  have hm : j y ∈ D.proj cov ⁻¹ᵁ k.S := by
    change D.proj cov (j y) ∈ k.S
    rw [← Scheme.Hom.comp_apply, b, hy]
    exact K.mem x hx
  obtain ⟨a, ⟨ha, hw⟩, u⟩ :=
    F.stalk_vector hdim tor (sq := sq) hi hy eq rfl hz
  refine ⟨a, ⟨ha, hw, ?_⟩, fun v hv => u v ⟨hv.1, hv.2.1⟩⟩
  intro l
  refine Reads.pulled ha j e hm rfl (D.coord cov k (C.t k l)) l
    (D.dom cov U k.S).le ?_
  change sectionMap P π (D.q cov U) k.S (C.tensor cov U k) l = _
  rw [C.section_eq]
  rfl

end Liu1912.Cartan.Based.PairGlue

