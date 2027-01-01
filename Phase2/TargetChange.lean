module

public import TargetCurve
public import CurveChange

/-! The generic cocharacter changes by exactly the substitution already
used on the source. The identity is on coordinate functions before
taking orders and is valid for an arbitrary deck transformation. -/

@[expose] public section
noncomputable section
namespace Liu1912.Target
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveGlobal Curve Quadratic Branch
open scoped TensorProduct
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y) (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  {n : ℕ} [MulAction G (Fin n)] [MulAction.IsPretransitive G (Fin n)]
  [AlgebraicGeometry.IsIntegral (quotient ρ f hf (Fin n))]
  [Algebra X.functionField Y.functionField]
  {A M : Type} [CommRing A] [Bialgebra X.functionField A] [AddCommGroup M]
  (e : AddMonoidAlgebra Y.functionField M ≃ₐc[Y.functionField] Y.functionField ⊗[X.functionField] A)
  (weights : Fin n → M →+ ℤ) (law : ByLabel ρ f hf e weights)

include law in
theorem cocharacter_move [IsLocallyNoetherian Y] {y z : Y} (g : G) (hg : (ρ g).asIso.hom y = z)
    (v : completedAt y ≃+* O) (w : completedAt z ≃+* O) (j : Fin n) (a : A) :
    AddMonoidAlgebra.mapRingHom ℤ (expansion w) (atLabel e (weights (g • j)) a) =
      AddMonoidAlgebra.mapRingHom ℤ (discLift (changeAbove (ρ g).asIso hg v w)).toRingHom
        (AddMonoidAlgebra.mapRingHom ℤ (expansion v) (atLabel e (weights j) a)) := by
  let U := discLift (changeAbove (ρ g).asIso hg v w)
  have he : expansion w = (U.toRingHom.comp (expansion v)).comp (genericPull (ρ g).asIso.hom) := by
    apply RingHom.ext
    intro b
    have hu (a : completedAt z) :
        (v (completedPull (ρ g).asIso.hom hg a) : L) = U.symm.toRingHom (w a : L) := by
      apply U.injective
      change discLift (changeAbove (ρ g).asIso hg v w) (v _ : L) = U (U.symm (w a : L))
      rw [discLift_coe, changeAbove_pull, RingEquiv.apply_symm_apply]
    exact U.symm_apply_eq.mp
      (expansion_pull (ρ g).asIso.hom hg w v U.symm.toRingHom hu b).symm
  rw [he, by_label_move ρ f hf e weights law, AddMonoidAlgebra.mapRingHom_comp]
  rfl

end Liu1912.Target
