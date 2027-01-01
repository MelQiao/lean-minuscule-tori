module

public import CurveIdentify
public import CurveInvert

/-! Functoriality of expansions for a map of pointed integral curves.
Test on the stalk, then extend to all rational functions, poles included. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveGlobal
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveFibre Quadratic Curve
open scoped TensorProduct Pointwise

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (f : Y ⟶ X) [AlgebraicGeometry.Surjective f]
  {x : X} {y : Y} (h : f y = x)

theorem genericPull_point (a : X.presheaf.stalk x) :
    genericPull f (algebraMap (X.presheaf.stalk x) X.functionField a) =
      algebraMap (Y.presheaf.stalk y) Y.functionField (pointPull f h a) := by
  obtain ⟨U, hu, b, rfl⟩ := X.presheaf.exists_germ_eq a
  have hy : y ∈ f ⁻¹ᵁ U := show f y ∈ U from h.symm ▸ hu
  have : Nonempty U := ⟨⟨x, hu⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨y, hy⟩⟩
  rw [pointPull_germ f h le_rfl hu hy, X.algebraMap_germ_eq_germToFunctionField hu,
    Y.algebraMap_germ_eq_germToFunctionField hy]
  exact genericPull_apply f (U := U) (V := f ⁻¹ᵁ U) le_rfl b

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  (v : completedAt x ≃+* O) (w : completedAt y ≃+* O)

/-- The same substitution computes the pullback at every pole. -/
theorem expansion_pull (τ : L →+* L)
    (he : ∀ a, (w (completedPull f h a) : L) = τ (v a : L)) (b : X.functionField) :
    expansion w (genericPull f b) = τ (expansion v b) := by
  have hh : (expansion w).comp (genericPull f) = τ.comp (expansion v) := by
    apply IsFractionRing.ringHom_ext (A := X.presheaf.stalk x)
    intro a
    rw [RingHom.comp_apply, genericPull_point f h, expansion_stalk, RingHom.comp_apply,
      expansion_stalk, ← he, completedPull, FormalMap.pull_affine]
  exact DFunLike.congr_fun hh b

theorem expansion_change (v' : completedAt x ≃+* O) (b : X.functionField) :
    expansion v' b = discLift (v.symm.trans v') (expansion v b) := by
  have hh : expansion v' = (discLift (v.symm.trans v')).toRingHom.comp (expansion v) := by
    apply IsFractionRing.ringHom_ext (A := X.presheaf.stalk x)
    intro a
    rw [expansion_stalk, RingHom.comp_apply, expansion_stalk]
    change _ = discLift (v.symm.trans v')
      (v (algebraMap (X.presheaf.stalk x) (completedAt x) a) : L)
    rw [discLift_coe, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  exact DFunLike.congr_fun hh b

end Liu1912.CurveGlobal
