module

public import ArrowMonomial
public import TargetBranch

/-! Base change the generic morphism itself, then use the
equivariant section over K to hit every stabilizer point. -/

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
  (act : ∀ χ, tau (K ⊗[F] A) (branchSplit e v ι (mon _ χ)) =
    branchSplit e v ι (mon _ (b.act χ)))
variable {G V : Type} [CommRing G] [HopfAlgebra F G] [AddCommGroup V] [Module F V]
  (C : Centralizer F G A V)

local notation "tor" => (ramified (A := K ⊗[F] A) (branchSplit e v ι) act)
local notation "bc" => (Algebra.TensorProduct.map (AlgHom.id K K) μ)

include gen hs pair hμ in
/-- The pullback used for Transfer is exactly the base change of μ. -/
theorem gives_transfer :
    ∃ J : Transfer tor R, J.phi = bc :=
  ⟨⟨bc, monomial W e u f μ hμ v ι pair σ hs R gen⟩, rfl⟩

variable (J : Transfer (ramified (A := K ⊗[F] A) (branchSplit e v ι) act) R)
  (hJ : J.phi = Algebra.TensorProduct.map (AlgHom.id K K) μ)

include hJ in
theorem transfer_image (q : S →ₐ[F] K) :
    J.onPoints (AlgHom.liftEquiv F K S K q) = C.rational K (image μ C q) := by
  apply (points K _).injective
  rw [image_rational]
  change (tor).points ((tor).points.symm ((AlgHom.liftEquiv F K S K q).comp J.phi)) = _
  rw [Equiv.apply_symm_apply, hJ]
  apply Algebra.TensorProduct.ext'
  intro a s
  rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul]
  rfl

include hJ in
theorem ramified_onto (simple : ∀ i, Frame T (T.s i)) :
    Function.Surjective (fun q : S →ₐ[F] K => image μ C q) := by
  intro a
  obtain ⟨p, hp⟩ := (J.assemble simple).1 (C.rational K a)
  obtain ⟨q, rfl⟩ := (AlgHom.liftEquiv F K S K).surjective p
  exact ⟨q, (C.rational K).injective ((transfer_image e μ v ι R act C J hJ q).symm.trans hp)⟩

end Liu1912.Arrow
