module

public import CurveSameRoot
public import CurveAllSheets

/-! Fix any smooth proper model with the given dense open immersion.
The comparison holds on this model, with the unique extended projection. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveScheme.FixedBase
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
variable {X Y V : Scheme.{0}} {G : Type} [Group G] [Finite G]
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P] [MulSemiringAction G P]
    {R : Type} [Fintype R] [MulAction G R] {α : R → P} {d : D}
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
    (hdim : topologicalKrullDim X = 1) {U : X.Opens}
    (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Etale p]
    (τ : G →* Aut V)
    (A : Atlas (p ≫ U.ι) τ U d α)
    {Z : Scheme.{0}} {Δ : Type} [Group Δ] {δ : G →* Δ}
    {d₀ : Z ⟶ X} {σ : Δ →* Aut Z}
    (E : Auxiliary (p ≫ U.ι) τ δ d₀ σ)
    {r : ℕ} {simple : Fin r → G} (S : Roots R simple)
    {n : ℕ} [NeZero n] {m : ℤ} (T : Table n r m) [MulAction G (Fin n)]
    [MulAction.IsPretransitive G (Fin n)]

def OnModel (hdim : topologicalKrullDim X = 1) (f : Y ⟶ X) (i : V ⟶ Y) : Prop :=
  letI := (regular_noetherian π hdim p).1
  letI := (regular_noetherian π hdim p).2.1
  letI := (regular_noetherian π hdim p).2.2
  let q := p ≫ U.ι
  ∃ (ρ : G →* Aut Y)
    (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (sq : i ≫ f = q)
    (_ : IsOpenImmersion i) (_ : AlgebraicGeometry.IsFinite f)
    (_ : AlgebraicGeometry.Surjective f) (_ : AlgebraicGeometry.IsIntegral Y),
    DenseRange i ∧ Smooth (f ≫ π) ∧ IsProper (f ≫ π) ∧
    ConnectedSpace Y ∧ topologicalKrullDim Y = 1 ∧
    (∀ f' : Y ⟶ X, i ≫ f' = q → f' = f) ∧
    (∃! e : Y ≅ q.normalization, i ≫ e.hom = q.toNormalization ∧
      e.hom ≫ q.fromNormalization = f) ∧
    (∃ e : V ≅ (f ⁻¹ᵁ U).toScheme, e.hom ≫ (f ⁻¹ᵁ U).ι = i ∧ e.hom ≫ (f ∣_ U) = p) ∧
    (∀ g, i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i) ∧
    (∀ μ : G →* Aut Y, (∀ g, i ≫ (μ g).asIso.hom = (τ g).asIso.hom ≫ i) → μ = ρ) ∧
    RegularPart f ρ U ∧
    (letI := (genericPull f).toAlgebra
     letI := fieldAction ρ
     IsGaloisGroup G X.functionField Y.functionField) ∧
    (∀ g, ∀ j : Fin n, (ρ g).asIso.hom ≫ label ρ f hf (g • j) = label ρ f hf j) ∧
    (∀ j : Fin n, label ρ f hf j ≫ toBase ρ f hf (Fin n) = f ∧
      AlgebraicGeometry.IsFinite (label ρ f hf j) ∧ AlgebraicGeometry.Surjective (label ρ f hf j)) ∧
    (∀ (W : Scheme.{0}) (k : Fin n → (Y ⟶ W)), (∀ g j, (ρ g).asIso.hom ≫ k (g • j) = k j) →
      ∃! b : quotient ρ f hf (Fin n) ⟶ W, ∀ j, label ρ f hf j ≫ b = k j) ∧
    AlgebraicGeometry.IsFinite (toBase ρ f hf (Fin n)) ∧
    AlgebraicGeometry.Surjective (toBase ρ f hf (Fin n)) ∧
    (AlgebraicGeometry.IsIntegral (quotient ρ f hf (Fin n)) ∧
      ConnectedSpace (quotient ρ f hf (Fin n)) ∧
      topologicalKrullDim (quotient ρ f hf (Fin n)) = 1 ∧
      Smooth (toBase ρ f hf (Fin n) ≫ π) ∧ IsProper (toBase ρ f hf (Fin n) ≫ π)) ∧
    (letI := LocallyOfFiniteType.isLocallyNoetherian π
     letI := quotient_integral ρ f hf (Fin n)
     letI := toBase_surjective ρ f hf (Fin n)
     letI := (genericPull (toBase ρ f hf (Fin n))).toAlgebra
     ∃ (R₀ : Type) (_ : CommRing R₀) (_ : Algebra X.functionField R₀),
       Nonempty (CurveWeilBase.Model X.functionField R₀
         (quotient ρ f hf (Fin n)).functionField)) ∧
    ∃ aux : Y ⟶ Z, i ≫ aux = E.map ∧ aux ≫ d₀ = f ∧
      (∀ g, (ρ g).asIso.hom ≫ aux = aux ≫ (σ (δ g)).asIso.hom) ∧
      ∀ x : X, ∀ hx : IsClosed {x},
        (∃ y, f y = x) ∧ (∃ t : completedAt x, Irreducible t) ∧
        (∀ z : Z, d₀ z = x → ∃ y : Y, f y = x ∧ aux y = z) ∧
        (∀ t : completedAt x, Irreducible t →
          ForParameter π f ρ hf p i τ T simple x t ∧
          OnDiagram π f ρ hf p i τ d₀ aux E.map T simple x t ∧
          AllSheets π f ρ hf p i τ d₀ aux E.map σ E.deck T simple x t) ∧
        (x ∉ U →
          (∀ (y : Y) (hy : f y = x), AtBranch A i f sq S ρ y (hy.symm ▸ hx) ∧
            ∃ s : G, Table.IsReflection simple s ∧ ExactInertia ρ y s ∧
              SameRoot π p i f sq τ ρ hf A S T aux E.map x y hy hx s) ∧
          ∀ z : Z, d₀ z = x → ∀ s : G, Table.IsReflection simple s →
            ∃ (y : Y) (hy : f y = x), aux y = z ∧ ExactInertia ρ y s ∧
              SameRoot π p i f sq τ ρ hf A S T aux E.map x y hy hx s)

variable [Finite Δ] [AlgebraicGeometry.IsIntegral Z] [AlgebraicGeometry.IsFinite d₀]
    [AlgebraicGeometry.Surjective d₀] [Etale d₀] (onto : Function.Surjective δ)
    (tor : ∀ z : Z, IsClosed {d₀ z} → ∀ w : Z, d₀ w = d₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w)
    (πY : Y ⟶ Spec (.of ℂ)) [Smooth πY] [IsProper πY]
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)

include hi onto tor in
theorem Chosen.on_model (h : Chosen πY π p i τ A E S hdim T) :
    ∃! f : Y ⟶ X, i ≫ f = p ≫ U.ι ∧ f ≫ π = πY ∧ OnModel π p τ A E S T hdim f i := by
  obtain ⟨_, f, ρ, hf, e, hd, reg, sq, move, rest⟩ := h
  subst πY
  have hY := reg.connected_model
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hd
  have : IsDominant i := ⟨hi⟩
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from π]
    infer_instance
  have : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from (f ≫ π)]
    infer_instance
  have un : ∀ f' : Y ⟶ X, i ≫ f' = p ≫ U.ι → f' = f :=
    fun g hg => ext_of_isDominant i (hg.trans sq.symm)
  refine ⟨f, ⟨sq, rfl, ?_⟩, fun g hg => un g hg.1⟩
  obtain ⟨⟨points, localAt⟩, aux, ai, af, am, choose⟩ := rest
  have := LocallyOfFiniteType.isLocallyNoetherian π
  refine ⟨ρ, hf, sq, inferInstance, inferInstance, inferInstance, inferInstance,
    hi, inferInstance, inferInstance, hY, dimension_one_of_surjective f hdim, un,
    same_normalization π hdim p f i hi sq, identify_preimage f U p i hi sq, move, ?_, reg,
    galois_of_open π f hdim ρ hf reg.affine_orbit, label_deck ρ f hf,
    fun j => ⟨label_toBase ρ f hf j, label_finite ρ f hf j, label_surjective ρ f hf j⟩,
    fun _ => existsUnique_desc ρ f hf, toBase_finite ρ f hf (Fin n), toBase_surjective ρ f hf (Fin n),
    quotient_curve ρ f hf (Fin n) π hdim, ?_, aux, ai, af, am, fun x hx => ⟨(points x hx).1,
      (points x hx).2, choose_above f ρ hf aux d₀ δ onto σ af am tor x hx,
      ?_, ?_⟩⟩
  · intro μ hμ
    exact MonoidHom.ext fun g => Aut.ext (Iso.ext (ext_of_isDominant i ((hμ g).trans (move g).symm)))
  · have := quotient_integral ρ f hf (Fin n)
    have := toBase_surjective ρ f hf (Fin n)
    have := toBase_finite ρ f hf (Fin n)
    exact CurveWeilBase.exists_global (toBase ρ f hf (Fin n))
  · intro t ht
    have H := specialize π f ρ hf p i τ T simple (fun y hy => (localAt y hy).2) x hx t ht
    have J := H.with_diagram σ E.deck tor af ai hdim sq move reg hx
    exact ⟨H, J, J.all_sheets σ E.deck tor af hx⟩
  · intro hU
    have branch (y : Y) (hy : f y = x) : AtBranch A i f sq S ρ y (hy.symm ▸ hx) :=
      (localAt y (hy.symm ▸ hx)).1 (hy.symm ▸ hU)
    have atRoot (y : Y) (hy : f y = x) (s : G) (hs : ExactInertia ρ y s) :=
      same_root π p i f sq τ ρ hf A S T aux E.map ai x y hy hx hU s hs (branch y hy)
        (localAt y (hy.symm ▸ hx)).2
    constructor
    · intro y hy
      obtain ⟨s, hs, he⟩ := AtBranch.inertia A i f sq S ρ (branch y hy)
      exact ⟨branch y hy, s, hs, he, atRoot y hy s he⟩
    · intro z hz s hs
      obtain ⟨y, hy, hz', he, _⟩ := choose x hx hU z hz s hs
      exact ⟨y, hy, hz', he, atRoot y hy s he⟩

end Liu1912.Cartan

