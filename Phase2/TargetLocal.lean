module

public import TargetNormalized
public import TargetGeometric

/-! Page 383, before choosing any isomorphism with a split torus.
The subgroup is defined on the actual stabilizer by the unit condition
on all characters. The comparison also holds on its generic algebra. -/

@[expose] public section
noncomputable section
namespace Liu1912.Target.Centralizer
open Coalgebra WithConv
open scoped TensorProduct
attribute [local instance 80] groupOver
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {F G A V Ω : Type} [Field F] [CommRing G] [HopfAlgebra F G]
  [CommRing A] [HopfAlgebra F A] [AddCommGroup V] [Module F V]
  (C : Centralizer F G A V) (D : Type) [Field D] [Algebra F D]
  [Field Ω] [Algebra D Ω] (W : ValuationSubring Ω)

abbrev Local := Additive (C.stabilizer D)

def neutral : AddSubgroup (C.Local D) :=
  (directUnits W D (D ⊗[F] A)).comap (C.rational D).toAddMonoidHom

theorem neutral_iff (p : C.Local D) :
    p ∈ C.neutral D W ↔ unitTest W (A := D ⊗[F] A) (points D _ (C.rational D p)) :=
  Iff.rfl

section
variable [Algebra F Ω] [IsScalarTower F D Ω]

def geometricPoint (p : C.Local D) : Ω ⊗[F] A →ₐ[Ω] Ω :=
  AlgHom.liftEquiv F Ω A Ω ((IsScalarTower.toAlgHom F D Ω).comp
    ((C.includePoint D).symm p.toMul).ofConv)

theorem geometricPoint_value (p : C.Local D) (z : Ω ⊗[F] A) :
    extendPoint Ω (points D _ (C.rational D p)) (nest F D Ω A z) =
      C.geometricPoint D p z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul b a =>
    rw [nest_pure, extendPoint_pure, geometricPoint, AlgHom.liftEquiv_tmul, smul_eq_mul]
    change b * algebraMap D Ω (1 * ((C.includePoint D).symm p.toMul).ofConv a) = _
    rw [one_mul]
    rfl

/-- Directly on Ω ⊗[F] A, including every geometric character of the
generic centralizer. -/
theorem neutral_generic (p : C.Local D) :
    p ∈ C.neutral D W ↔ ∀ χ : Character Ω (Ω ⊗[F] A),
      W.valuation (C.geometricPoint D p (χ (.single 1 1))) = 1 := by
  rw [neutral_iff]
  let n := nest F D Ω A
  constructor
  · intro h χ
    rw [← geometricPoint_value]
    exact h (n.toBialgHom.comp χ)
  · intro h χ
    have hx := h (n.symm.toBialgHom.comp χ)
    change W.valuation (C.geometricPoint D p (n.symm (χ (.single 1 1)))) = 1 at hx
    rw [← geometricPoint_value, show nest F D Ω A = n from rfl, n.apply_symm_apply] at hx
    exact hx

end

variable [IsCocomm F A]

instance normal : (C.neutral D W).Normal :=
  AddSubgroup.normal_comap (C.rational D).toAddMonoidHom

abbrev Q := C.Local D ⧸ C.neutral D W

def classOf : C.Local D →+ C.Q D W := QuotientAddGroup.mk' (C.neutral D W)

def compare : C.Q D W ≃+ (Points D (D ⊗[F] A) ⧸ directUnits W D (D ⊗[F] A)) :=
  QuotientAddGroup.congr _ _ (C.rational D)
    (AddSubgroup.map_comap_eq_self_of_surjective (C.rational D).surjective _)

theorem compare_class (p : C.Local D) :
    C.compare D W (C.classOf D W p) =
      QuotientAddGroup.mk' (directUnits W D (D ⊗[F] A)) (C.rational D p) := rfl

end Liu1912.Target.Centralizer
