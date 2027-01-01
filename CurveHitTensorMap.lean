module

public import CurveHitTensor

/-! Restriction of a pullback of a tensor power along a commutative
square. The map does not involve any frame. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Hit
open TensorProduct

variable {A B C E D F : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    [Algebra A B] [Algebra C E] [Algebra ℂ B] [Algebra ℂ E] [Algebra A C]
    [AddCommGroup D] [Module A D] [AddCommGroup F] [Module C F]
    [Module A F] [IsScalarTower A C F]
    (n : ℕ) (f : D →ₗ[A] F) (b : B →ₐ[ℂ] E)
    (square : ∀ a, b (algebraMap A B a) = algebraMap C E (algebraMap A C a))

def mapPower : TensorPower A n D →ₛₗ[algebraMap A C] TensorPower C n F :=
  let h := PiTensorProduct.lift
    (((PiTensorProduct.tprod C (s := fun _ : Fin n => F)).restrictScalars A).compLinearMap
      (fun _ => f))
  { toFun := h
    map_add' := map_add _
    map_smul' := fun a x => (map_smul h a x).trans (IsScalarTower.algebraMap_smul C a _).symm }

theorem mapPower_pure (v : D) :
    mapPower (C := C) n f (purePower A n v) = purePower C n (f v) := by
  exact PiTensorProduct.lift.tprod (φ :=
    ((PiTensorProduct.tprod C (s := fun _ : Fin n => F)).restrictScalars A).compLinearMap
      (fun _ => f)) (fun _ => v)

include square in
def squareMap : B →ₛₗ[algebraMap A C] E where
  toFun := b
  map_add' := map_add _
  map_smul' a x := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, square]

include square in
def tensorMap : B ⊗[A] TensorPower A n D →ₗ[ℂ] E ⊗[C] TensorPower C n F where
  toFun := TensorProduct.map (squareMap b square) (mapPower n f)
  map_add' := map_add _
  map_smul' c t := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul x v =>
      rw [smul_tmul', TensorProduct.map_tmul, TensorProduct.map_tmul, smul_tmul']
      exact congrArg (fun z : E => z ⊗ₜ[C] mapPower n f v) (map_smul b c x)

include square in
theorem tensorMap_pure (x : B) (v : D) :
    tensorMap n f b square (x ⊗ₜ[A] purePower A n v) =
      b x ⊗ₜ[C] purePower C n (f v) := by
  change TensorProduct.map (squareMap b square) (mapPower n f)
    (x ⊗ₜ[A] purePower A n v) = _
  rw [TensorProduct.map_tmul, mapPower_pure]
  rfl

end Liu1912.Cartan.Based.Hit
