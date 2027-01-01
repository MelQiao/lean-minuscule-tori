module

public import ArrowRebase

/-! The substitution on the lower Laurent field is defined
before choosing an upper point. It intertwines the two inclusions of
the function field. The square commutes with the upper substitution. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open AlgebraicGeometry CategoryTheory CurveScheme CurveGlobal CurveFibre
open Target CurveWeilBase WithConv Coalgebra Quadratic CurveQuotient
open FreeAbelianGroup Curve
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
  {x : X} (d e : completedAt x ≃+* O) {D : Type} [Field D] (T : L ≃+* D)

def substitution : @AlgEquiv X.functionField D D _ _ _
    (T.toRingHom.comp (expansion d)).toAlgebra (T.toRingHom.comp (expansion e)).toAlgebra := by
  let a := (T.symm.trans (discLift (d.symm.trans e))).trans T
  refine @AlgEquiv.mk X.functionField D D _ _ _ (T.toRingHom.comp (expansion d)).toAlgebra
    (T.toRingHom.comp (expansion e)).toAlgebra a.toEquiv (map_mul a) (map_add a) ?_
  intro r
  change T (discLift (d.symm.trans e) (T.symm (T (expansion d r)))) = T (expansion e r)
  rw [RingEquiv.symm_apply_apply, expansion_change d e r]

theorem substitution_self (a : D) : substitution d d T a = a := by
  have h : discLift (d.symm.trans d) = RingEquiv.refl L := by
    apply RingEquiv.toRingHom_injective
    apply IsFractionRing.ringHom_ext (A := O)
    intro z
    change discLift (d.symm.trans d) (z : L) = (z : L)
    rw [discLift_coe, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  change T (discLift (d.symm.trans d) (T.symm a)) = a
  rw [h]
  exact T.apply_symm_apply a

variable [Algebra D L] (k : O →+* O)
  (hT : ∀ a : O, algebraMap D L (T (a : L)) = (k a : L))
  {f : Y ⟶ X} {y z : Y} (hy : f y = x) (hz : f z = x)
  (g : Y ≅ Y) (hg : g.hom y = z) (hf : g.hom ≫ f = f)
  (v : completedAt y ≃+* O) (w : completedAt z ≃+* O)
  (hv : ∀ a, v (completedPull f hy a) = k (d a))
  (hw : ∀ a, w (completedPull f hz a) = k (e a))

include hT hv hw hf in
theorem substitution_above (a : D) :
    algebraMap D L (substitution d e T a) =
      discLift (changeAbove g hg v w) (algebraMap D L a) := by
  let α := (algebraMap D L).comp T.toRingHom
  have square : α.comp (discLift (d.symm.trans e)).toRingHom =
      (discLift (changeAbove g hg v w)).toRingHom.comp α := by
    apply IsFractionRing.ringHom_ext (A := O)
    intro t
    change algebraMap D L (T (discLift (d.symm.trans e) (t : L))) =
      discLift (changeAbove g hg v w) (algebraMap D L (T (t : L)))
    rw [discLift_coe, hT, hT, discLift_coe, changeAbove_base g hg v w f hf hy hz d e k hv hw]
  have eq := DFunLike.congr_fun square (T.symm a)
  change _ = discLift (changeAbove g hg v w) (algebraMap D L (T (T.symm a))) at eq
  rw [RingEquiv.apply_symm_apply] at eq
  exact eq

end Liu1912.Arrow
