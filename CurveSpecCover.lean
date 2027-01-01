module

public import CurveSpecChart
public import CurveGenericScheme

/-! The quotient chart for a geometric deck action. The support lies over
the original point of X. Labels give the same point exactly on diagonal
orbits. The pullback is computed in the original completed stalk of Y. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveSpec
open AlgebraicGeometry CategoryTheory CurveScheme Fibre.Affine Quadratic
open scoped Pointwise

variable {X Y : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)

theorem over_curve (x : U) (E : Type) [CommRing E] [Algebra Γ(X, U) E] (z : space E) :
    (base Γ(X, U) E ≫ hU.fromSpec) z = x.val ↔
      base Γ(X, U) E z = point (hU.primeIdealOf x).asIdeal := by
  rw [Scheme.Hom.comp_apply, ← hU.fromSpec_primeIdealOf x]
  exact hU.fromSpec.isOpenEmbedding.injective.eq_iff

variable {G : Type} [Group G] (ρ : G →* Aut Y) (f : Y ⟶ X)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)

/-- The diagonal action fixes the quotient map as a scheme morphism. -/
theorem chartSheet_deck (U : X.Opens) {I : Type} [MulAction G I] (g : G) (j : I) :
    letI := (f.app U).hom.toAlgebra
    letI := deckAction ρ (stable_preimage ρ f hf U)
    letI := deck_scalar ρ f hf U
    (ρ g).asIso.hom.resLE (f ⁻¹ᵁ U) (f ⁻¹ᵁ U) (stable_preimage ρ f hf U g) ≫
      chartSheet G Γ(X, U) (f ⁻¹ᵁ U) (g • j) = chartSheet G Γ(X, U) (f ⁻¹ᵁ U) j := by
  let _ := (f.app U).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have := deck_scalar ρ f hf U
  rw [chartSheet, chartSheet, ← Category.assoc, ← Scheme.Opens.toSpecΓ_SpecMap_appLE,
    Category.assoc, sheet, sheet, ← Spec.map_comp]
  apply congrArg ((f ⁻¹ᵁ U).toSpecΓ ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change deckMap ρ (stable_preimage ρ f hf U) g (projection G (g • j) a) = projection G j a
  rw [projection_smul]
  have e := inv_smul_smul g (projection G j a)
  change deckMap ρ (stable_preimage ρ f hf U) (g⁻¹)⁻¹ _ = _ at e
  rwa [inv_inv] at e

section
variable [IsAffineHom f] [Finite G] (I : Type) [MulAction G I] [Finite I]

theorem exists_chartSheet (x : U) :
    letI := (f.app U).hom.toAlgebra
    letI := deckAction ρ (stable_preimage ρ f hf U)
    letI := deck_scalar ρ f hf U
    ∀ z : space (invariant G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) I),
      (base Γ(X, U) _ ≫ hU.fromSpec) z = x.val →
      ∃ (y : f ⁻¹ᵁ U) (j : I), f y.val = x.val ∧ z = chartSheet G Γ(X, U) (f ⁻¹ᵁ U) j y := by
  let _ := (f.app U).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have := deck_scalar ρ f hf U
  intro z hz
  let p := (hU.primeIdealOf x).asIdeal
  let D := invariant G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) I
  let t : Support p D := ⟨z, (over_curve hU x D z).mp hz⟩
  obtain ⟨w, hw⟩ := (orbitSupport (B := Γ(Y, f ⁻¹ᵁ U)) (I := I) p G).surjective t
  obtain ⟨⟨c, j⟩, rfl⟩ := Quotient.exists_rep w
  obtain ⟨y, rfl⟩ := (CurveScheme.fibreEquiv f hU x).surjective c
  have hy : f y.val ∈ U := y.property.symm ▸ x.property
  exact ⟨⟨y.val, hy⟩, j, y.property, congrArg Subtype.val hw.symm⟩

include hU in
theorem chartSheet_eq (x : U) (y z : {w : Y // f w = x.val})
    (hy : f y.val ∈ U) (hz : f z.val ∈ U) (i j : I) :
    letI := (f.app U).hom.toAlgebra
    letI := deckAction ρ (stable_preimage ρ f hf U)
    letI := deck_scalar ρ f hf U
    chartSheet G Γ(X, U) (f ⁻¹ᵁ U) i ⟨y.val, hy⟩ =
      chartSheet G Γ(X, U) (f ⁻¹ᵁ U) j ⟨z.val, hz⟩ ↔
      ∃ g : G, (ρ g).asIso.hom z.val = y.val ∧ g • j = i := by
  let _ := (f.app U).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have := deck_scalar ρ f hf U
  let p := (hU.primeIdealOf x).asIdeal
  let c := CurveScheme.fibreEquiv f hU x
  let act (g : G) : {w : Y // f w = x.val} :=
    ⟨(ρ g).asIso.hom z.val, by rw [← Scheme.Hom.comp_apply, hf, z.property]⟩
  have move (g : G) : g • c z = c (act g) :=
    Subtype.ext (deck_prime ρ (stable_preimage ρ f hf U) (hU.preimage f) g ⟨z.val, hz⟩)
  refine (sheet_eq p G (c y) (c z) i j).trans ?_
  apply exists_congr
  intro g
  rw [move, Equiv.apply_eq_iff_eq, Subtype.ext_iff]
end

variable [AlgebraicGeometry.IsFinite f] (y : Y) (hy : f y ∈ U) (hx : IsClosed {f y})
  {n : ℕ} [MulAction G (Fin n)]

theorem onFormalFibre_curve (dc : completedAt y ≃+* O) (j : Fin n) :
    letI := (f.app U).hom.toAlgebra
    letI := deckAction ρ (stable_preimage ρ f hf U)
    letI := deck_scalar ρ f hf U
    letI : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := finite_sections f hU
    let p := (hU.primeIdealOf ⟨f y, hy⟩).asIdeal
    let c := CurveScheme.fibreEquiv f hU ⟨f y, hy⟩ ⟨y, rfl⟩
    letI : p.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨f y, hy⟩ hx
    letI : ((hU.preimage f).primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal :=
      Ideal.IsMaximal.of_liesOver_isMaximal c.val p
    let D := invariant G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) (Fin n)
    ∀ a : ∀ q : p.primesOver D, discAt q,
      onFormalFibre G p c ((sectionToStalk (hU.preimage f) ⟨y, hy⟩).trans dc) j a =
        (dc (evalOnChart G p (hU.preimage f) ⟨y, hy⟩ (comap_point f hU (hU.preimage f) y hy)
          j (formalFamily p D a)) : L) := by
  let _ := (f.app U).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have := deck_scalar ρ f hf U
  have : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := finite_sections f hU
  intro p c _ a
  have : p.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨f y, hy⟩ hx
  have : ((hU.preimage f).primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal :=
    Ideal.IsMaximal.of_liesOver_isMaximal c.val p
  exact onFormalFibre_chart G p (hU.preimage f) ⟨y, hy⟩ (comap_point f hU (hU.preimage f) y hy)
    dc j a

end Liu1912.CurveSpec
