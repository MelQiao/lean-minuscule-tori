module

public import CurveFreeAction
public import Mathlib.RingTheory.TensorProduct.Maps

/-! The affine scheme of pairs is a base change of the Cartan
quotient. Averaging commutes with this base change, which need
not be flat. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.FreeAction
open scoped TensorProduct

variable (D A C B W : Type) [CommRing D] [CommRing A] [CommRing C] [CommRing B]
    [Algebra D A] [Algebra D C] [Algebra D B] [Algebra A B] [Algebra C B]
    [IsScalarTower D A B] [IsScalarTower D C B] [Algebra.IsPushout D A C B]
    [Group W] [Fintype W] [MulSemiringAction W C] [MulSemiringAction W B]
    [SMulCommClass W D C] [SMulCommClass W A B] [Algebra.IsInvariant D C W]
    (inj : Function.Injective (algebraMap D C)) (unit : IsUnit (Fintype.card W : D))
    (move : ∀ (w : W) c, w • algebraMap C B c = algebraMap C B (w • c))

include inj unit move in
theorem base_change :
    Function.Injective (algebraMap A B) ∧ Algebra.IsInvariant A B W := by
  obtain ⟨T, ht⟩ := exists_trace D (B := C) (W := W) inj
  have h1 : T 1 = Fintype.card W := by
    apply inj
    simp [ht]
  let e := Algebra.IsPushout.equiv D A C B
  let s (z : B) := TensorProduct.rid D A (T.lTensor A (e.symm z))
  have ts (a : A) (c : C) :
      s (e (a ⊗ₜ[D] c)) = algebraMap D A (T c) * a := by
    simp only [s, AlgEquiv.symm_apply_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      Algebra.smul_def]
  have sa (a : A) : s (algebraMap A B a) = algebraMap D A (Fintype.card W) * a := by
    simpa only [e, Algebra.IsPushout.equiv_tmul, map_one, mul_one, h1] using ts a 1
  have tr (z : B) : algebraMap A B (s z) = ∑ w : W, w • z := by
    obtain ⟨t, rfl⟩ := e.surjective z
    induction t with
    | tmul a c =>
      rw [ts, map_mul, ← IsScalarTower.algebraMap_apply D A B,
        IsScalarTower.algebraMap_apply D C B, ht, map_sum, mul_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      dsimp only [e]
      rw [Algebra.IsPushout.equiv_tmul, smul_mul', smul_algebraMap, move]
    | add a b ha hb =>
      simp only [map_add, s, smul_add, Finset.sum_add_distrib] at ha hb ⊢
      rw [ha, hb]
  refine ⟨fun {a b} h => ?_, ⟨fun z hz => ?_⟩⟩
  · exact (unit.map (algebraMap D A)).mul_left_cancel (by rw [← sa, ← sa, h])
  · obtain ⟨d, hd⟩ := unit.exists_right_inv
    refine ⟨s z * algebraMap D A d, ?_⟩
    rw [map_mul, tr, ← IsScalarTower.algebraMap_apply D A B]
    simp only [hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm _ z, mul_assoc, ← map_natCast (algebraMap D B), ← map_mul, hd, map_one, mul_one]

end Liu1912.Cartan.FreeAction
