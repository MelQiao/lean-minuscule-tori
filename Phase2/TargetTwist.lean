module

public import TargetGeneric

/-! Conjugation of the embedded generic fibre. Only scalar coefficients
are twisted. The permutation of characters is a consequence. -/

@[expose] public section
noncomputable section
namespace Liu1912.Target
open Coalgebra Bialgebra Quadratic Branch
open scoped TensorProduct
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring

variable {F E A M : Type} [Field F] [Field E] [Algebra F E]
  [Algebra F K] [Algebra F L] [IsScalarTower F K L]
  [CommRing A] [Bialgebra F A] [AddCommGroup M]
  (e : AddMonoidAlgebra E M ≃ₐc[E] E ⊗[F] A)
  (v w : E →ₐ[F] L) (hw : ∀ z, w z = twist (v z))

include hw in
theorem twist_specialization (x : M) :
    tau (K ⊗[F] A) (nest F K L A (specialize v e (mon M x))) =
      nest F K L A (specialize w e (mon M x)) := by
  change tau _ (nest F K L A (specialize v e (.single x 1))) =
    nest F K L A (specialize w e (.single x 1))
  rw [specialize_mon, specialize_mon]
  generalize e (.single x 1) = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add, map_add]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, hw,
      nest_pure, nest_pure, tau_pure]

variable {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} (b : Branch T)
  (q : M ≃+ characters T)
  (f : Fin n → M →+ ℤ) (pair : ∀ i x, f i x = evaluate i (q x))

def branchSplit :
    AddMonoidAlgebra L (characters T) ≃ₐc[L] Split (K ⊗[F] A) :=
  (reindex q (specialize v e)).trans (nest F K L A)

include hw pair in
theorem branch_action
    (same : ∀ i a, AddMonoidAlgebra.mapRingHom ℤ w.toRingHom (atLabel e (f (b.s i)) a) =
      AddMonoidAlgebra.mapRingHom ℤ v.toRingHom (atLabel e (f i) a))
    (χ : characters T) :
    tau (K ⊗[F] A) (branchSplit e v q (mon _ χ)) = branchSplit e v q (mon _ (b.act χ)) := by
  have ht := transition q (specialize v e) (specialize w e) f pair b.s
    (fun i => axis_compare e v w (f i) (f (b.s i)) (same i)) χ (b.act χ) (act_eval b χ)
  change tau _ (nest F K L A (reindex q (specialize v e) (mon _ χ))) =
    nest F K L A (reindex q (specialize v e) (mon _ (b.act χ)))
  rw [← ht, reindex_mon, reindex_mon, twist_specialization e v w hw]

end Liu1912.Target
