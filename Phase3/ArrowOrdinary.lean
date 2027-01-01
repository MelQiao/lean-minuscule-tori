module

public import ArrowOrder

/-! At an ordinary place all Laurent tuples occur. Apply the
integral section before quotienting to hit actual stabilizer points. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open Target CurveGlobal CurveWeilBase WithConv Coalgebra Quadratic Branch FreeAbelianGroup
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
  (σ : Fin n → L ⊗[F] E →ₐ[L] L)
  (hs : ∀ j a z, σ j (a ⊗ₜ[F] z) = algebraMap L L a * v (u j z))
  [NeZero n] {r : ℕ} {k : ℤ} {T : Table n r k}
  (ι : M ≃+ characters T)
  (pair : ∀ j x, f j x = evaluate j (ι x))
variable {G V : Type} [CommRing G] [HopfAlgebra F G] [AddCommGroup V] [Module F V]
  (C : Centralizer F G A V)

include hs in
omit [NeZero n] in
theorem tuples (split : Function.Bijective (sheets u)) :
    Function.Surjective (fun q : S →ₐ[F] L => factor W σ q) := by
  let _ := v.toRingHom.toAlgebra
  have := viaTower v
  intro a
  obtain ⟨z, hz⟩ := (project_bijective (D := L) u split).2 (fun i => (a i).toMul)
  obtain ⟨q, rfl⟩ := (W.represents L).2 z
  refine ⟨q, ?_⟩
  funext i
  apply Additive.ext
  refine Eq.trans ?_ (congrFun hz i)
  apply Units.ext
  rw [factor_val]
  change σ i (Algebra.TensorProduct.comm F E L (CurveWeilBase.push F q W.universal).val) =
    Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom F H L).comp (u i))
      (AlgHom.id F L) _ (CurveWeilBase.push F q W.universal).val
  generalize (CurveWeilBase.push F q W.universal).val = t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | tmul a b =>
    rw [Algebra.TensorProduct.comm_tmul, hs, Algebra.TensorProduct.lift_tmul, mul_comm]
    rfl

local notation "readL" => (ordinary (A := L ⊗[F] A) (specialize v e))

include hs hμ pair in
theorem ordinary_product (q : S →ₐ[F] L) (x : M) :
    readL (C.rational L (image μ C q)) x = Unramified.product T (factor W σ q) (ι x) := by
  apply Additive.ext
  apply Units.ext
  rw [ordinary_value, image_rational]
  have eq : AlgHom.liftEquiv F L A L (q.comp μ) = extendToL (q.comp μ) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rfl
  rw [eq, local_read W e u f μ hμ v σ hs]
  simp only [pair]
  rfl

include hs hμ pair in
theorem ordinary_onto (split : Function.Bijective (sheets u))
    {s : Fin n → Fin n} (frame : Frame T s) :
    Function.Surjective (fun q : S →ₐ[F] L => image μ C q) := by
  intro y
  let a := (readL (C.rational L y)).comp ι.symm.toAddMonoidHom
  obtain ⟨q, hq⟩ := tuples W u v σ hs split (fun j => a (frame.project j))
  refine ⟨q, (C.rational L).injective ((readL).injective ?_)⟩
  apply AddMonoidHom.ext
  intro x
  rw [ordinary_product W e u f μ hμ v σ hs ι pair C, show factor W σ q = _ from hq,
    Unramified.section_product frame a]
  exact DFunLike.congr_arg (readL (C.rational L y)) (ι.symm_apply_apply x)

end Liu1912.Arrow
