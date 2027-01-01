module

public import WeilPoints

/-! Base change for Res(E/F) Gm. The comparison is multiplicative and
natural on arbitrary commutative test algebras. The source algebra is
ordered as in WeilPoints, with the test ring on the right. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveWeilBase
open Quadratic
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring

variable (F M E : Type) [CommRing F] [CommRing M] [CommRing E] [Algebra F M] [Algebra F E]
  (D : Type) [CommRing D] [Algebra M D] [Algebra F D] [IsScalarTower F M D]

/-- The tensor comparison for a test algebra D. -/
def tensor : E ⊗[F] D ≃+* (M ⊗[F] E) ⊗[M] D :=
  ((Algebra.TensorProduct.comm F E D).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange F M M D E).symm.toRingEquiv).trans
      (Algebra.TensorProduct.comm M D (M ⊗[F] E)).toRingEquiv

theorem tensor_tmul (a : E) (z : D) :
    tensor F M E D (a ⊗ₜ[F] z) = (1 ⊗ₜ[F] a) ⊗ₜ[M] z := by
  change Algebra.TensorProduct.comm M D (M ⊗[F] E)
    ((Algebra.TensorProduct.cancelBaseChange F M M D E).symm (z ⊗ₜ[F] a)) = _
  rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.comm_tmul]

def units : (E ⊗[F] D)ˣ ≃* ((M ⊗[F] E) ⊗[M] D)ˣ :=
  Units.mapEquiv (tensor F M E D).toMulEquiv

variable {F M E D} {D' : Type} [CommRing D'] [Algebra M D'] [Algebra F D']
  [IsScalarTower F M D']

abbrev change (F E : Type) [CommRing F] [CommRing E] [Algebra F E]
    {A B : Type} [CommRing A] [CommRing B] [Algebra F A] [Algebra F B] (f : A →ₐ[F] B) :
    E ⊗[F] A →ₐ[F] E ⊗[F] B := Algebra.TensorProduct.map (AlgHom.id F E) f

abbrev push (F : Type) [CommRing F] {E A B : Type} [CommRing E] [CommRing A] [CommRing B]
    [Algebra F E] [Algebra F A] [Algebra F B] (f : A →ₐ[F] B) :
    (E ⊗[F] A)ˣ →* (E ⊗[F] B)ˣ :=
  Units.map (change F E f).toRingHom.toMonoidHom

theorem tensor_natural (f : D →ₐ[M] D') (z : E ⊗[F] D) :
    tensor F M E D' (change F E (f.restrictScalars F) z) =
      change M (M ⊗[F] E) f (tensor F M E D z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a x =>
    rw [change, Algebra.TensorProduct.map_tmul, tensor_tmul, tensor_tmul]
    rfl

theorem natural (f : D →ₐ[M] D') (u : (E ⊗[F] D)ˣ) :
    units F M E D' (push F (f.restrictScalars F) u) =
      push M f (units F M E D u) :=
  Units.ext (tensor_natural f u.val)

/-- An affine presentation of the generic Weil restriction, via its universal unit. -/
structure Model (F R E : Type) [CommRing F] [CommRing R] [CommRing E]
    [Algebra F R] [Algebra F E] where
  universal : (E ⊗[F] R)ˣ
  represents : ∀ (A : Type) [CommRing A] [Algebra F A],
    Function.Bijective (fun p : R →ₐ[F] A => push F p universal)

variable {R : Type} [CommRing R] [Algebra F R] (W : Model F R E) (M)

/-- The pullback of the universal unit to the extended coordinate ring. -/
def Model.extended : ((M ⊗[F] E) ⊗[M] (M ⊗[F] R))ˣ :=
  units F M E (M ⊗[F] R) (push F Algebra.TensorProduct.includeRight W.universal)

theorem Model.eval (p : M ⊗[F] R →ₐ[M] D) :
    push M p (W.extended M) =
      units F M E D (push F ((AlgHom.liftEquiv F M R D).symm p) W.universal) := by
  rw [Model.extended, ← natural]
  apply congrArg (units F M E D)
  apply Units.ext
  change change F E (p.restrictScalars F)
    (change F E Algebra.TensorProduct.includeRight W.universal.val) =
      change F E ((AlgHom.liftEquiv F M R D).symm p) W.universal.val
  generalize W.universal.val = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul a x => rfl

/-- No extra F-algebra structure on a test M-algebra is required. -/
def Model.baseChange : Model M (M ⊗[F] R) (M ⊗[F] E) where
  universal := W.extended M
  represents A _ _ := by
    let _ := Algebra.compHom A (algebraMap F M)
    have : IsScalarTower F M A := IsScalarTower.of_algebraMap_eq' rfl
    convert (units F M E A).bijective.comp
      ((W.represents A).comp (AlgHom.liftEquiv F M R A).symm.bijective) using 1
    exact funext (W.eval M)

/-- Specialization to the exact local presentation used in CurveResult. -/
def Model.ramified [Algebra F K] : Weil (K ⊗[F] R) (K ⊗[F] E) where
  universal := (W.baseChange K).universal
  represents := (W.baseChange K).represents

end Liu1912.CurveWeilBase
