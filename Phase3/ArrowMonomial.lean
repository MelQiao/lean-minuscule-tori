module

public import ArrowGeometric
public import TargetTwist

/-! The missing identity in Transfer, on the full coordinate
algebra after extension from K to L. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open Target CurveGlobal CurveWeilBase WithConv Coalgebra Quadratic Branch FreeAbelianGroup
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem word_read {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k}
    {B : Type} [CommRing B] [Algebra L B]
    (g : AddMonoidAlgebra L (Words (Fin n)) →ₐ[L] B) (z : Fin n → Bˣ)
    (hz : ∀ i, g (mon _ (of i)) = (z i).val) (χ : characters T) :
    g (mon _ (exponents χ)) = ∏ j, ((z j) ^ evaluate j χ).val := by
  let h := (g.toRingHom.toMonoidHom.comp (AddMonoidAlgebra.of L (Words (Fin n)))).toHomUnits
  have he (i) : h (Multiplicative.ofAdd (of i)) = z i := Units.ext (hz i)
  change (h (Multiplicative.ofAdd (exponents χ))).val = _
  rw [exponents, ofAdd_sum, map_prod, Units.coe_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [ofAdd_zsmul, map_zpow, he]

variable {F H E S A M : Type} [Field F] [Field H] [Algebra F H]
  [CommRing E] [Algebra F E] [CommRing S] [Algebra F S]
  [CommRing A] [HopfAlgebra F A] [AddCommGroup M]
  (W : Model F S E)
  (e : AddMonoidAlgebra H M ≃ₐc[H] H ⊗[F] A)
  [IsCocomm F A] {n : ℕ} (u : Fin n → E →ₐ[F] H) (f : Fin n → M →+ ℤ)
  (μ : A →ₐ[F] S) (hμ : Over W e u f μ)
  [Algebra F K] [Algebra F L] [IsScalarTower F K L] (v : H →ₐ[F] L)
  [NeZero n] {r : ℕ} {k : ℤ} {T : Table n r k} {b : Branch T}
  (ι : M ≃+ characters T)
  (pair : ∀ j x, f j x = evaluate j (ι x))
  (σ : Fin n → K ⊗[F] E →ₐ[K] L)
  (hs : ∀ j a z, σ j (a ⊗ₜ[F] z) = algebraMap K L a * v (u j z))
  (R : Source b (K ⊗[F] S))
  (gen : ∀ j, Algebra.TensorProduct.cancelBaseChange F K L L S
    (R.split (mon _ (of j))) =
    Algebra.TensorProduct.map ((AlgHom.liftEquiv F K E L).symm (σ j))
      (AlgHom.id F S) W.universal.val)

omit [IsCocomm F A] in
theorem pull_nest (z : L ⊗[F] A) :
    Algebra.TensorProduct.cancelBaseChange F K L L S
        (pull (Algebra.TensorProduct.map (AlgHom.id K K) μ) (nest F K L A z)) =
      Algebra.TensorProduct.map (AlgHom.id L L) μ z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add]
  | tmul a b =>
    rw [nest_pure, pull, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.cancelBaseChange_tmul]
    simp

include gen hs pair hμ in
theorem monomial (χ : characters T) :
    pull (Algebra.TensorProduct.map (AlgHom.id K K) μ)
        (branchSplit e v ι (mon _ χ)) = R.split (mon _ (exponents χ)) := by
  apply (Algebra.TensorProduct.cancelBaseChange F K L L S).injective
  let g := (Algebra.TensorProduct.cancelBaseChange F K L L S).toAlgHom.comp R.split.toAlgHom
  have hz (j : Fin n) :
      g (mon _ (of j)) = (sheetUnit W (v.comp (u j))).val := by
    have he : (AlgHom.liftEquiv F K E L).symm (σ j) = v.comp (u j) := by
      apply AlgHom.ext
      intro z
      rw [AlgHom.liftEquiv_symm_apply, hs, map_one, one_mul]
      rfl
    exact (gen j).trans (by rw [he]; rfl)
  change Algebra.TensorProduct.cancelBaseChange F K L L S
    (pull _ (nest F K L A (reindex ι (specialize v e) (mon _ χ)))) = g _
  rw [pull_nest, reindex_mon, specialize_monomial W e u f μ hμ,
    word_read g (fun j => sheetUnit W (v.comp (u j))) hz]
  simp only [pair, AddEquiv.apply_symm_apply]

end Liu1912.Arrow
