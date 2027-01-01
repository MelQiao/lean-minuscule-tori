module

public import CurveTensorModel
public import CurveSchemeComparison
public import CurveSchemeDegree
public import CurveQuotientFinite

/-! The two Laurent expansions at a chosen point start on the actual stalk.
On the labelled quotient, the generic pullback of a chart function is the
corresponding coordinate. Equality there determines the maps on all fractions. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveGlobal
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveTensor CurveSpec
open Curve Fibre.Affine Quadratic
open scoped TensorProduct

section
variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
  {x : X} (d : completedAt x ≃+* O)

/-- Laurent expansion via the fraction field of the stalk. It is independent of the
affine neighbourhood used to compute the tensor product. -/
def expansion : X.functionField →+* L := by
  let p := IsLocalRing.maximalIdeal (X.presheaf.stalk x)
  have := IsHausdorff.of_isDomain p (Ideal.IsMaximal.ne_top inferInstance)
  exact IsFractionRing.lift (CompletedOrder.affine_injective p d)

theorem expansion_stalk (a : X.presheaf.stalk x) :
    expansion d (algebraMap (X.presheaf.stalk x) X.functionField a) =
      (d (algebraMap (X.presheaf.stalk x) (completedAt x) a) : L) := by
  unfold expansion
  rw [IsFractionRing.lift_algebraMap]
  rfl

variable {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) (a : U)
  [(hU.primeIdealOf a).asIdeal.IsMaximal] (d : completedAt (a : X) ≃+* O)

theorem expansion_section (z : Γ(X, U)) :
    expansion d (algebraMap Γ(X, U) X.functionField z) =
      CompletedOrder.affine (hU.primeIdealOf a).asIdeal ((sectionToStalk hU a).trans d) z := by
  change expansion d (X.germToFunctionField U z) = _
  rw [← X.algebraMap_germ_eq_germToFunctionField a.property, expansion_stalk]
  change _ = (d (sectionToStalk hU a (algebraMap Γ(X, U) _ z)) : L)
  rw [sectionToStalk_apply]

theorem quadratic_tower :
    letI := quadraticScalars (hU.primeIdealOf a).asIdeal ((sectionToStalk hU a).trans d)
    letI := (evenField.toRingHom.comp (expansion d)).toAlgebra
    IsScalarTower Γ(X, U) X.functionField K := by
  let _ := quadraticScalars (hU.primeIdealOf a).asIdeal ((sectionToStalk hU a).trans d)
  let _ := (evenField.toRingHom.comp (expansion d)).toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun z =>
    congrArg evenField (expansion_section hU a d z).symm

theorem split_tower :
    letI := splitScalars (hU.primeIdealOf a).asIdeal ((sectionToStalk hU a).trans d)
    letI := (expansion d).toAlgebra
    IsScalarTower Γ(X, U) X.functionField L := by
  let _ := splitScalars (hU.primeIdealOf a).asIdeal ((sectionToStalk hU a).trans d)
  let _ := (expansion d).toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun z => (expansion_section hU a d z).symm
end

/-- Functoriality of a generic germ for a map between two affine charts. -/
theorem chart_pullback {Z Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z]
    [AlgebraicGeometry.IsIntegral Y] {D B : Type} [CommRing D] [CommRing B]
    [Nontrivial D] [Nontrivial B] (i : space D ⟶ Z) [IsOpenImmersion i]
    (j : space B ⟶ Y) [IsOpenImmersion j] (g : Y ⟶ Z) [AlgebraicGeometry.Surjective g]
    (φ : D →+* B) (h : j ≫ g = Spec.map (CommRingCat.ofHom φ) ≫ i) (z : D) :
    genericPull g (chartPull i z) = chartPull j (φ z) := by
  have := chart_nonempty i
  have hV := (isAffineOpen_top _).image_of_isOpenImmersion i
  let _ := (φ.comp (chartIso i).inv.hom).toAlgebra
  have he : j ≫ g = base Γ(Z, i ''ᵁ ⊤) B ≫ hV.fromSpec := by
    rw [h, ← chartIso_fromSpec i]
    change _ = Spec.map ((chartIso i).inv ≫ CommRingCat.ofHom φ) ≫ _
    rw [Spec.map_comp_assoc, ← Spec.map_comp_assoc (chartIso i).hom,
      Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  have hh := chartPull_over j g hV he ((chartIso i).hom z)
  change chartPull j (φ ((chartIso i).inv ((chartIso i).hom z))) = _ at hh
  rw [Iso.hom_inv_id_apply] at hh
  exact hh.symm

section
variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] {G : Type} [Group G] [Finite G]
  (ρ : G →* Aut Y) (f : Y ⟶ X) [IsAffineHom f] (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  {I : Type} [MulAction G I] [Finite I] (U : X.affineOpens) [Nonempty (f ⁻¹ᵁ U.1)]
  [AlgebraicGeometry.IsIntegral (quotient ρ f hf I)]

local notation "D" => (ring ρ f hf I (Subtype.val U))

theorem label_pull [Nontrivial D] (j : I) [AlgebraicGeometry.Surjective (label ρ f hf j)]
    (z : D) :
    letI := (f.app U.1).hom.toAlgebra
    letI := deckAction ρ (stable_preimage ρ f hf U.1)
    letI := deck_scalar ρ f hf U.1
    genericPull (label ρ f hf j) (chartPull (chart ρ f hf I U) z) =
      algebraMap Γ(Y, f ⁻¹ᵁ U.1) Y.functionField (projection G j z) := by
  let _ := (f.app U.1).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U.1)
  have := deck_scalar ρ f hf U.1
  have hV := U.2.preimage f
  rw [← chartPull_fromSpec hV]
  apply chart_pullback (chart ρ f hf I U) hV.fromSpec (label ρ f hf j) (projection G j).toRingHom
  rw [← IsAffineOpen.isoSpec_inv_ι, Category.assoc, ι_label ρ f hf U]
  change hV.isoSpec.inv ≫ (hV.isoSpec.hom ≫ _) ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  rfl
end

/-- A sheet on the tensor product is determined by the regular functions on any
nonempty affine chart. The resulting formula also applies to functions with poles. -/
theorem sheet_tmul {F E D M : Type} [Field F] [Field E] [CommRing D] [Field M]
    [Algebra F E] [Algebra F M] [Algebra M L] (g : D →+* E)
    (hg : letI := g.toAlgebra
          IsFractionRing D E)
    (s : M ⊗[F] E →ₐ[M] L) (v : E →+* L)
    (hs : ∀ z, s (1 ⊗ₜ[F] g z) = v (g z)) (t : M) (w : E) :
    s (t ⊗ₜ[F] w) = algebraMap M L t * v w := by
  let _ := g.toAlgebra
  have : IsFractionRing D E := hg
  have eq : s.toRingHom.comp (Algebra.TensorProduct.includeRight (R := F)).toRingHom = v :=
    IsFractionRing.ringHom_ext (A := D) hs
  have e : s (1 ⊗ₜ[F] w) = v w := DFunLike.congr_fun eq w
  rw [← e, ← s.commutes, ← map_mul, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rfl

section
variable {X Y Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  [AlgebraicGeometry.IsIntegral Z] [IsLocallyNoetherian Y]
  (q : Z ⟶ X) [AlgebraicGeometry.Surjective q] (g : Y ⟶ Z) [AlgebraicGeometry.Surjective g]
  {y : Y} (dc : completedAt y ≃+* O) {F : Type} [Field F]
  [Algebra X.functionField F] [Algebra F L]

/-- Restriction of a generic projection to the base recovers the chosen scalar map. -/
theorem base_compatibility (f : Y ⟶ X) [AlgebraicGeometry.Surjective f] (e : g ≫ q = f) :
    letI := (genericPull q).toAlgebra
    ∀ σ : F ⊗[X.functionField] Z.functionField →ₐ[F] L,
    (∀ t w, σ (t ⊗ₜ[X.functionField] w) =
      algebraMap F L t * expansion dc (genericPull g w)) →
    (expansion dc).comp (genericPull f) = (algebraMap F L).comp (algebraMap X.functionField F) := by
  let _ := (genericPull q).toAlgebra
  intro σ hσ
  have hp : (genericPull g).comp (genericPull q) = genericPull f := by
    apply CommRingCat.hom_ext_iff.mp
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk (genericPoint X))]
    change Spec.map (CommRingCat.ofHom (genericPull q) ≫
      CommRingCat.ofHom (genericPull g)) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, spec_generic q, ← Category.assoc,
      spec_generic, Category.assoc, e]
    exact (spec_generic f).symm
  apply RingHom.ext
  intro a
  rw [← hp, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
  have ha := hσ 1 (genericPull q a)
  rw [map_one, one_mul] at ha
  rw [← ha]
  change σ (1 ⊗ₜ[X.functionField] algebraMap X.functionField Z.functionField a) = _
  rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul, ← σ.commutes,
    Algebra.TensorProduct.algebraMap_apply]
  rfl

variable [AlgebraicGeometry.IsFinite q] {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
  {V : Y.Opens} [Nonempty V] (hV : IsAffineOpen V) (hy : y ∈ V)
  [(hV.primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal]
  {D : Type} [CommRing D] [Nontrivial D] [Algebra Γ(X, U) D] [Algebra ℂ D]
  (i : space D ⟶ Z) [IsOpenImmersion i] (hi : i ≫ q = base Γ(X, U) D ≫ hU.fromSpec)
  (φ : D →+* Γ(Y, V)) [Algebra Γ(X, U) F] [IsScalarTower Γ(X, U) X.functionField F]
  {p : Ideal Γ(X, U)} (M : Model p F D) (σ : (∀ z, M.F z) →ₐ[F] L)

/-- The regular chart computation and the pullback of a generic germ suffice to
identify a whole projection on the tensor product of function fields. -/
theorem model_sheet
    (hg : ∀ z, genericPull g (chartPull i z) = algebraMap Γ(Y, V) Y.functionField (φ z))
    (hσ : ∀ z, σ (M.e (1 ⊗ₜ[Γ(X, U)] z)) = CompletedOrder.affine
      (hV.primeIdealOf ⟨y, hy⟩).asIdeal ((sectionToStalk hV ⟨y, hy⟩).trans dc) (φ z)) :
    letI := (genericPull q).toAlgebra
    ∀ t w, σ (modelEquiv i q hU hi M (t ⊗ₜ[X.functionField] w)) =
      algebraMap F L t * expansion dc (genericPull g w) := by
  let _ := (genericPull q).toAlgebra
  refine sheet_tmul (chartPull i) (chart_fractionRing i)
    (σ.comp (modelEquiv i q hU hi M).toAlgHom) ((expansion dc).comp (genericPull g)) ?_
  intro z
  change σ (modelEquiv i q hU hi M _) = expansion dc (genericPull g _)
  rw [hg, expansion_section hV ⟨y, hy⟩ dc, ← hσ]
  congr 1
  exact funext fun v => (modelEquiv_chart i q hU hi M z v).trans (M.affine z v).symm

end
end Liu1912.CurveGlobal
