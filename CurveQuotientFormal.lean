module

public import CurveQuotientPoints

/-! Comparison at the actual points of the quotient. It is uniform in the
formal function, the label, and the coordinate on the upper curve. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory Limits Scheme.AffineZariskiSite CurveScheme Fibre.Affine
open CurveFibre Quadratic
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] (ρ : G →* Aut Y)
  (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  [Finite G] [AlgebraicGeometry.IsFinite f]
  {U : X.Opens} (hU : IsAffineOpen U) (y : Y) (hy : f y ∈ U) (hx : IsClosed {f y})
  (n : ℕ) [MulAction G (Fin n)]

set_option maxHeartbeats 1000000 in
theorem formal_comparison :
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
    let l := toBase ρ f hf (Fin n)
    ∃ (e : p.primesOver D ≃ Points l (f y))
      (R : Functions l (f y) ≃+* (∀ q : p.primesOver D, discAt q)),
      (∀ j, e (image G p (c, j)) = atLabel ρ f hf y j) ∧
      (∀ a q, Test l (e q) a ↔ Curve.TestFunction q (R a)) ∧
      (∀ a, (∀ z, a z ≠ 0) ↔ ∀ q, R a q ≠ 0) ∧
      (∀ q, ∃ v : completedAt (e q).val ≃+* discAt q, ∀ a, R a q = v (a (e q))) ∧
      ∀ (dc : completedAt y ≃+* O) j a,
        onFormalFibre G p c ((sectionToStalk (hU.preimage f) ⟨y, hy⟩).trans dc) j (R a) =
          (dc (read ρ f hf y j a) : L) := by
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
  let D := invariant G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) (Fin n)
  let l := toBase ρ f hf (Fin n)
  let i : CurveSpec.space D ⟶ quotient ρ f hf (Fin n) := chart ρ f hf (Fin n) ⟨U, hU⟩
  have : IsOpenImmersion i := chart_open ρ f hf (Fin n) ⟨U, hU⟩
  have hi : i ≫ l = CurveSpec.base Γ(X, U) D ≫ hU.fromSpec :=
    chart_toBase ρ f hf (Fin n) ⟨U, hU⟩
  have hc : l ⁻¹ᵁ U = i.opensRange := toBase_preimage ρ f hf (Fin n) ⟨U, hU⟩
  let e := pointsEquiv l hU x i hi hc
  let R := onChart l hU x i hi hc
  have he (j : Fin n) : e (image G p (c, j)) = atLabel ρ f hf y j :=
    Subtype.ext (label_local ρ f hf ⟨U, hU⟩ ⟨y, hy⟩ j).symm
  refine ⟨e, R, he, onChart_test l hU x i hi hc, onChart_nonzero l hU x i hi hc,
    fun q => ⟨discEquiv l hU x i hi q, fun _ => rfl⟩, ?_⟩
  intro dc j a
  let q := image G p (c, j)
  have hz : label ρ f hf j y = (toPoint l hU x i hi q).val := congrArg Subtype.val (he j).symm
  rw [CurveSpec.onFormalFibre_curve hU ρ f hf y hy hx dc j (R a), read_at ρ f hf y j _ hz]
  exact congrArg (fun z => (dc z : L)) (pull_onChart l hU x i hi hc a q (label ρ f hf j)
    (localLabel ρ f hf U j) (ι_label ρ f hf ⟨U, hU⟩ j) ⟨y, hy⟩ rfl hz)

end Liu1912.CurveQuotient

