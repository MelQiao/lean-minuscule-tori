module

public import CurveSpecFormal
public import CurveSpecOpen

/-! The actual map from an open of the covering curve to the affine
quotient, and the pullback to the ambient completed stalk. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveSpec
open AlgebraicGeometry CategoryTheory CurveScheme Fibre.Affine Quadratic
open scoped Pointwise

variable (G : Type) [Group G] {X Y : Scheme.{0}} {I : Type} [MulAction G I]

section
variable (A : Type) [CommRing A] (V : Y.Opens) [Algebra A Γ(Y, V)]
  [MulSemiringAction G Γ(Y, V)] [SMulCommClass G A Γ(Y, V)]

def chartSheet (j : I) : V.toScheme ⟶ space (invariant G A Γ(Y, V) I) :=
  V.toSpecΓ ≫ sheet G A Γ(Y, V) j

theorem chartSheet_over (j : I) :
    chartSheet G A V j ≫ base A (invariant G A Γ(Y, V) I) = V.toSpecΓ ≫ base A Γ(Y, V) := by
  rw [chartSheet, Category.assoc, sheet_over]

theorem chartSheet_finite (hV : IsAffineOpen V) [Module.Finite A Γ(Y, V)] (j : I) :
    AlgebraicGeometry.IsFinite (chartSheet G A V j) := by
  have := sheet_finite G (A := A) (B := Γ(Y, V)) j
  change AlgebraicGeometry.IsFinite (hV.isoSpec.hom ≫ sheet G A Γ(Y, V) j)
  infer_instance

theorem chartSheet_surjective (hV : IsAffineOpen V) [Module.Finite A Γ(Y, V)]
    [MulAction.IsPretransitive G I] (j : I) :
    AlgebraicGeometry.Surjective (chartSheet G A V j) := by
  have := sheet_surjective G (A := A) (B := Γ(Y, V)) j
  change AlgebraicGeometry.Surjective (hV.isoSpec.hom ≫ sheet G A Γ(Y, V) j)
  infer_instance

variable {A V} (p : Ideal A) (hV : IsAffineOpen V) (y : V)
  (hc : p = (hV.primeIdealOf y).asIdeal.comap (algebraMap A Γ(Y, V)))

def above (hc : p = (hV.primeIdealOf y).asIdeal.comap (algebraMap A Γ(Y, V))) :
    p.primesOver Γ(Y, V) :=
  ⟨(hV.primeIdealOf y).asIdeal, inferInstance, ⟨hc⟩⟩

theorem chartSheet_point (j : I) :
    chartSheet G A V j y = point (image G p (above p hV y hc, j)).val := rfl

variable [p.IsMaximal] [Module.Finite A Γ(Y, V)]

/-- Pull a formal function back along the j-th map from V, then use
the canonical identification of its stalk with that of Y. -/
def evalOnChart (j : I) :
    (∀ z : Support p (invariant G A Γ(Y, V) I), completedAt z.val) →+* completedAt y.val :=
  (toAmbient y).toRingHom.comp
    ((completedPull (chartSheet G A V j) (chartSheet_point G p hV y hc j)).comp
      (Pi.evalRingHom _
        (supportEquiv p (invariant G A Γ(Y, V) I) (image G p (above p hV y hc, j)))))

theorem chart_square [Finite I] [(hV.primeIdealOf y).asIdeal.IsMaximal] (j : I) :
    (toAmbient y).toRingHom.comp
      ((completedPull (chartSheet G A V j) (chartSheet_point G p hV y hc j)).comp
        (completedOver p (image G p (above p hV y hc, j))).toRingHom) =
    (sectionToStalk hV y).toRingHom.comp
      (FormalMap.pull (projection G j).toRingHom (p := (image G p (above p hV y hc, j)).val)
        (q := (above p hV y hc).val) le_rfl) := by
  have : (image G p (above p hV y hc, j)).val.IsMaximal := Fibre.Affine.isMaximal G p _
  exact fromOpen_square y (projection G j).toRingHom hV (chartSheet_point G p hV y hc j) le_rfl

variable {n : ℕ} [MulAction G (Fin n)]

theorem onFormalFibre_chart [(hV.primeIdealOf y).asIdeal.IsMaximal]
    (dc : completedAt y.val ≃+* O) (j : Fin n)
    (a : ∀ q : p.primesOver (invariant G A Γ(Y, V) (Fin n)), discAt q) :
    onFormalFibre G p (above p hV y hc) ((sectionToStalk hV y).trans dc) j a =
      (dc (evalOnChart G p hV y hc j (formalFamily p (invariant G A Γ(Y, V) (Fin n)) a)) : L) := by
  have e := DFunLike.congr_fun (chart_square G p hV y hc j) (a (image G p (above p hV y hc, j)))
  exact congrArg (fun z => (dc z : L)) e.symm
end

theorem chartSheet_to_curve (f : Y ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)
    [MulSemiringAction G Γ(Y, f ⁻¹ᵁ U)] (j : I) :
    letI := (f.app U).hom.toAlgebra
    ∀ [SMulCommClass G Γ(X, U) Γ(Y, f ⁻¹ᵁ U)],
      chartSheet G Γ(X, U) (f ⁻¹ᵁ U) j ≫
        base Γ(X, U) (invariant G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) I) ≫ hU.fromSpec =
      (f ⁻¹ᵁ U).ι ≫ f := by
  let _ := (f.app U).hom.toAlgebra
  intro _
  rw [← Category.assoc, chartSheet_over]
  change ((f ⁻¹ᵁ U).toSpecΓ ≫ Spec.map (f.app U)) ≫ hU.fromSpec = _
  rw [Scheme.Opens.toSpecΓ_naturality, Category.assoc, hU.toSpecΓ_fromSpec,
    morphismRestrict_ι]

end Liu1912.CurveSpec
