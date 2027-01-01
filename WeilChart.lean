module

public import WeilPoints
public import Mathlib.RingTheory.TensorProduct.Pi

/-! The canonical chart over the splitting field. The input is a splitting
of the finite algebra E, not of the Weil restriction's coordinate ring R. -/

@[expose] public section
noncomputable section
namespace Liu1912
namespace Weil
open Quadratic TensorProduct FreeAbelianGroup
variable {R E : Type} [CommRing R] [Algebra K R] [CommRing E] [Algebra K E]
variable {I : Type} [Fintype I] [DecidableEq I] (W : Weil R E) (e : Split E ≃ₐ[L] (I → L))

def sheet (j : I) : E →ₐ[K] L :=
  ((Pi.evalAlgHom L (fun _ : I => L) j).comp e.toAlgHom).restrictScalars K |>.comp
    Algebra.TensorProduct.includeRight

section
attribute [local instance 2500] Algebra.toModule Algebra.toSMul
variable (D : Type) [CommRing D] [Algebra L D] [Algebra K D] [IsScalarTower K L D]

def distribute : (E ⊗[K] D) ≃ₐ[K] (I → D) :=
  (Algebra.TensorProduct.comm K E D).trans <| AlgEquiv.restrictScalars K <|
    (Algebra.TensorProduct.cancelBaseChange K L L D E).symm.trans <|
      (Algebra.TensorProduct.congr (AlgEquiv.refl (R := L) (A₁ := D)) e).trans
        (Algebra.TensorProduct.piScalarRight L L D I)

theorem distribute_tmul (a : E) (d : D) (j : I) :
    distribute e D (a ⊗ₜ[K] d) j = algebraMap L D (sheet e j a) * d := by
  change Algebra.TensorProduct.piScalarRight L L D I
    (d ⊗ₜ[L] e (1 ⊗ₜ[K] a)) j = _
  rw [Algebra.TensorProduct.piScalarRight_tmul_apply]
  exact Algebra.smul_def _ _

def expand (p : R →ₐ[K] D) : Split R →ₐ[L] D :=
  Algebra.TensorProduct.lift (Algebra.ofId L D) p (fun _ _ => Commute.all _ _)

def extendEquiv : (R →ₐ[K] D) ≃ (Split R →ₐ[L] D) where
  toFun := expand D
  invFun q := (q.restrictScalars K).comp Algebra.TensorProduct.includeRight
  left_inv p := by
    apply AlgHom.ext
    intro a
    change expand D p (1 ⊗ₜ[K] a) = p a
    rw [expand, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  right_inv q := by
    apply Algebra.TensorProduct.ext'
    intro l a
    rw [expand, Algebra.TensorProduct.lift_tmul]
    change algebraMap L D l * q (1 ⊗ₜ[K] a) = _
    rw [← q.commutes, ← map_mul]
    change q ((l ⊗ₜ[K] (1 : R)) * (1 ⊗ₜ[K] a)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

def evalUnits (q : Split R →ₐ[L] D) (j : I) : Dˣ :=
  Units.map q.toRingHom.toMonoidHom (W.coordinate (sheet e j))

theorem eval_bijective : Function.Bijective (W.evalUnits e D) := by
  let h := (Units.mapEquiv (distribute e D).toMulEquiv).trans (MulEquiv.piUnits (M := fun _ : I => D))
  have H := h.bijective.comp (W.represents D)
  apply (Function.Bijective.of_comp_iff _ (extendEquiv (R := R) D).bijective).mp
  convert H using 1
  funext p j
  apply Units.ext
  suffices ∀ z : E ⊗[K] R, expand D p
      (Algebra.TensorProduct.map (sheet e j) (AlgHom.id K R) z) =
      distribute e D (Algebra.TensorProduct.map (AlgHom.id K E) p z) j from
    this W.universal.val
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y ih jh =>
    rw [map_add, map_add, ih, jh, map_add, map_add, Pi.add_apply]
  | tmul a x =>
    rw [Algebra.TensorProduct.map_tmul, expand, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.map_tmul, distribute_tmul]
    rfl

end

abbrev LaurentRing (I : Type) := AddMonoidAlgebra L (Words I)

def variablesOf (I : Type) (j : I) : (LaurentRing I)ˣ :=
  (AddMonoidAlgebra.of L (Words I)).toHomUnits (Multiplicative.ofAdd (of j))

def liftUnits {D : Type} [CommRing D] [Algebra L D] (z : I → Dˣ) :
    LaurentRing I →ₐ[L] D :=
  let a := FreeAbelianGroup.lift (fun j => Additive.ofMul (z j))
  let g : Multiplicative (Words I) →* D :=
    { toFun := fun x => (a x.toAdd).toMul.val
      map_one' := by change (a 0).toMul.val = 1; rw [map_zero]; rfl
      map_mul' := by
        intro x y
        change (a (x.toAdd + y.toAdd)).toMul.val = _
        rw [map_add]
        rfl }
  AddMonoidAlgebra.lift L D _ g

omit [Fintype I] [DecidableEq I] in
theorem liftUnits_of {D : Type} [CommRing D] [Algebra L D] (z : I → Dˣ) (j : I) :
    liftUnits z (mon _ (of j)) = (z j).val := by
  rw [liftUnits, mon, AddMonoidAlgebra.lift_of]
  change ((FreeAbelianGroup.lift (fun i => Additive.ofMul (z i))) (of j)).toMul.val = _
  rw [lift_apply_of]
  rfl

def onWords {D : Type} [CommRing D] (p : LaurentRing I →+* D) :
    Words I →+ Additive Dˣ :=
  AddMonoidHom.mk' (fun x => Additive.ofMul (Units.map p.toMonoidHom
    ((AddMonoidAlgebra.of L (Words I)).toHomUnits (Multiplicative.ofAdd x)))) (by
    intro x y
    apply Additive.ext
    exact map_mul ((Units.map p.toMonoidHom).comp
      (AddMonoidAlgebra.of L (Words I)).toHomUnits) (Multiplicative.ofAdd x)
      (Multiplicative.ofAdd y))

omit [Fintype I] [DecidableEq I] in
theorem words_ext {D : Type} [CommRing D] [Algebra L D] (p q : LaurentRing I →ₐ[L] D)
    (h : ∀ j, p (mon _ (of j)) = q (mon _ (of j))) : p = q := by
  have H := on_letters (onWords p.toRingHom) (onWords q.toRingHom)
    (fun j => Additive.ext (Units.ext (h j)))
  apply (AddMonoidAlgebra.lift L D (Words I)).symm.injective
  apply MonoidHom.ext
  intro x
  exact congrArg (fun a : Additive Dˣ => a.toMul.val) (H x.toAdd)

def coordinates := fun j => W.coordinate (sheet e j)

attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring in
set_option maxHeartbeats 430000 in
theorem is_chart :
    ∃ f : LaurentRing I ≃ₐ[L] Split R, ∀ j, f (mon _ (of j)) = (W.coordinates e j).val := by
  let f := liftUnits (I := I) (D := Split R) (W.coordinates e)
  obtain ⟨g, hg⟩ := (W.eval_bijective e (LaurentRing I)).surjective (variablesOf I)
  have hf := liftUnits_of (D := Split R) (W.coordinates e)
  have h (j) : g (W.coordinates e j).val = mon _ (of j) :=
    congrArg Units.val (congrFun hg j)
  have fg : f.comp g = AlgHom.id L (Split R) := by
    apply (W.eval_bijective e (Split R)).injective
    funext j
    apply Units.ext
    change f (g (W.coordinates e j).val) = (W.coordinates e j).val
    rw [h]
    exact hf j
  have gf : g.comp f = AlgHom.id L (LaurentRing I) := by
    refine words_ext (I := I) (D := LaurentRing I) (g.comp f) (AlgHom.id L _) ?_
    intro j
    rw [AlgHom.comp_apply]
    exact (congrArg g (hf j)).trans (h j)
  exact ⟨AlgEquiv.ofAlgHom f g fg gf, hf⟩

end Weil
end Liu1912
