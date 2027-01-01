module

public import ArrowUnique

/-! The pullback on every character over L. First change scalars
in the generic identity of coordinate functions. Then evaluate on
arbitrary local representatives in either field D. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open Target CurveGlobal CurveWeilBase WithConv Coalgebra Quadratic
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {F H E S A M : Type} [Field F] [Field H] [Algebra F H]
  [CommRing E] [Algebra F E] [CommRing S] [Algebra F S]
  [CommRing A] [HopfAlgebra F A] [AddCommGroup M]
  (W : Model F S E)
  (e : AddMonoidAlgebra H M ≃ₐc[H] H ⊗[F] A)
  [IsCocomm F A] {n : ℕ} (u : Fin n → E →ₐ[F] H) (f : Fin n → M →+ ℤ)
  (μ : A →ₐ[F] S) (hμ : Over W e u f μ)
  [Algebra F L] (v : H →ₐ[F] L)

theorem sheet_change (i : Fin n) :
    Units.map (Algebra.TensorProduct.map v (AlgHom.id F S)).toRingHom.toMonoidHom
        (sheetUnit W (u i)) = sheetUnit W (v.comp (u i)) := by
  apply Units.ext
  change ((Algebra.TensorProduct.map v (AlgHom.id F S)).comp
    (Algebra.TensorProduct.map (u i) (AlgHom.id F S))) W.universal.val = _
  rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  rfl

include hμ in
theorem specialize_monomial (x : M) :
    Algebra.TensorProduct.map (AlgHom.id L L) μ (specialize v e (mon M x)) =
      ∏ j, ((sheetUnit W (v.comp (u j))) ^ f j x).val := by
  have commute (z : H ⊗[F] A) :
      Algebra.TensorProduct.map (AlgHom.id L L) μ
        (Algebra.TensorProduct.map v (AlgHom.id F A) z) =
      Algebra.TensorProduct.map v (AlgHom.id F S)
        (Algebra.TensorProduct.map (AlgHom.id H H) μ z) := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | tmul h a => simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  change Algebra.TensorProduct.map (AlgHom.id L L) μ (specialize v e (.single x 1)) = _
  rw [specialize_mon, commute, generic_monomial W e u f μ hμ, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [← sheet_change W u v, ← map_zpow]
  rfl

variable {D : Type} [Field D] [Algebra F D] [Algebra D L] [IsScalarTower F D L]
  (σ : Fin n → D ⊗[F] E →ₐ[D] L)
  (hs : ∀ j a b, σ j (a ⊗ₜ[F] b) = algebraMap D L a * v (u j b))

def factor (q : S →ₐ[F] D) (i : Fin n) : U :=
  Additive.ofMul (Units.map (σ i).toRingHom.toMonoidHom (weilUnit W q))

omit [Algebra F L] [IsScalarTower F D L] in
theorem factor_val (q : S →ₐ[F] D) (i : Fin n) :
    (factor W σ q i).toMul.val = σ i (weilUnit W q).val := rfl

def extendToL (q : S →ₐ[F] D) : L ⊗[F] S →ₐ[L] L :=
  AlgHom.liftEquiv F L S L ((IsScalarTower.toAlgHom F D L).comp q)

include hs in
theorem factor_sheet (q : S →ₐ[F] D) (j : Fin n) :
    (factor W σ q j).toMul =
      Units.map (extendToL q).toRingHom.toMonoidHom (sheetUnit W (v.comp (u j))) := by
  apply Units.ext
  rw [factor_val]
  change σ j (Algebra.TensorProduct.comm F E D (change F E q W.universal.val)) =
    extendToL q (Algebra.TensorProduct.map (v.comp (u j)) (AlgHom.id F S) W.universal.val)
  generalize W.universal.val = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb]
  | tmul a b =>
    rw [change, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul, hs,
      Algebra.TensorProduct.map_tmul, extendToL, AlgHom.liftEquiv_tmul, mul_comm]
    rfl

include hμ hs in
theorem local_read (q : S →ₐ[F] D) (x : M) :
    extendToL (q.comp μ) (specialize v e (mon M x)) =
      (∑ j, f j x • factor W σ q j).toMul.val := by
  have eq : extendToL (q.comp μ) =
      (extendToL q).comp (Algebra.TensorProduct.map (AlgHom.id L L) μ) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul]
    rfl
  rw [eq, AlgHom.comp_apply, specialize_monomial W e u f μ hμ, toMul_sum, Units.coe_prod]
  change (extendToL q).toRingHom.toMonoidHom _ = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [toMul_zsmul, factor_sheet W u v σ hs, ← map_zpow]
  rfl

end Liu1912.Arrow
