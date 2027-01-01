module

public import CurveRead
public import CurveGlobal
public import CurveQuotientFormal

/-! From a comparison on one affine chart to the meromorphic functions
on the actual geometric fibre. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory Limits Scheme.AffineZariskiSite CurveScheme Fibre.Affine
open CurveFibre Quadratic Curve
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] (ρ : G →* Aut Y)
  (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  [Finite G] [AlgebraicGeometry.IsFinite f]
  {U : X.Opens} (hU : IsAffineOpen U) (y : Y) (hy : f y ∈ U) (hx : IsClosed {f y})
  {n : ℕ} [MulAction G (Fin n)] {dc : completedAt y ≃+* O}
  {F E : Type} [Field F] [Algebra F L] [CommRing E] [Algebra F E]

set_option maxHeartbeats 1000000 in
theorem of_formal :
    letI := (f.app U).hom.toAlgebra
    letI := deckAction ρ (stable_preimage ρ f hf U)
    letI := deck_scalar ρ f hf U
    let p := (hU.primeIdealOf ⟨f y, hy⟩).asIdeal
    let c := CurveScheme.fibreEquiv f hU ⟨f y, hy⟩ ⟨y, rfl⟩
    letI : p.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨f y, hy⟩ hx
    letI : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := finite_sections f hU
    letI : ((hU.preimage f).primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal :=
      Ideal.IsMaximal.of_liesOver_isMaximal c.val p
    let D := invariant G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) (Fin n)
    ∀ [Algebra Γ(X, U) F] [Algebra ℂ D] (M : Model p F D)
      (σ : Fin n → (∀ z, M.F z) →ₐ[F] L) (N : E ≃ₐ[F] (∀ z, M.F z)),
      (∀ j a, σ j (M.regular a) = onFormalFibre G p c
        ((sectionToStalk (hU.preimage f) ⟨y, hy⟩).trans dc) j a) →
      ∃ P : Presentation ρ f hf (Fin n) y dc F E, ∀ j, P.σ j = (σ j).comp N.toAlgHom := by
  let _ := (f.app U).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have := deck_scalar ρ f hf U
  let x : U := ⟨f y, hy⟩
  let p := (hU.primeIdealOf x).asIdeal
  let c := CurveScheme.fibreEquiv f hU x ⟨y, rfl⟩
  have : p.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed x hx
  have : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := finite_sections f hU
  have : ((hU.preimage f).primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal :=
    Ideal.IsMaximal.of_liesOver_isMaximal c.val p
  let l := toBase ρ f hf (Fin n)
  intro _ _ _ _ _ M σ N hσ
  obtain ⟨e, R, _, _, _, h, hr⟩ := formal_comparison ρ f hf hU y hy hx n
  choose v hv using h
  let V := factorEquiv M e v
  refine ⟨⟨N.toRingEquiv.trans V.symm, fun j => (σ j).comp N.toAlgHom, ?_⟩, fun _ => rfl⟩
  intro j a
  change σ j (N (N.symm (factorEquiv M e v (regular l (f y) a)))) = _
  rw [AlgEquiv.apply_symm_apply, factor_regular, show (fun q => v q (a (e q))) = R a from
    funext fun q => (hv q a).symm, hσ, hr]

end Liu1912.CurveQuotient
