module

public import ArrowDescent
public import ArrowProduct
public import TargetLetter

/-! Liu, p. 384. Form the product of the labelled cocharacters at
the universal Weil point over the cameral function field H. Descend it
to F before choosing any local field. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open Target CurveWeilBase WithConv Coalgebra
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {F H E S A M : Type} [Field F] [Field H] [Algebra F H]
  [CommRing E] [Algebra F E] [CommRing S] [Algebra F S]
  [CommRing A] [Bialgebra F A] [AddCommGroup M]
  (W : Model F S E)
  (e : AddMonoidAlgebra H M ≃ₐc[H] H ⊗[F] A)

def sheetUnit (u : E →ₐ[F] H) : (H ⊗[F] S)ˣ :=
  Units.map (Algebra.TensorProduct.map u (AlgHom.id F S)).toRingHom.toMonoidHom W.universal

theorem sheet_val (u : E →ₐ[F] H) : (sheetUnit W u).val = sheet W u := rfl

section
variable (v : H →ₐ[F] H)

theorem move_eval (p : H ⊗[F] S →ₐ[F] H ⊗[F] S)
    (hp : ∀ a, p (algebraMap H (H ⊗[F] S) a) = algebraMap H _ (v a))
    (z : (H ⊗[F] S)ˣ) (x : AddMonoidAlgebra H ℤ) :
    p (evaluateUnit H z x) =
      evaluateUnit H (Units.map p.toRingHom.toMonoidHom z)
        (AddMonoidAlgebra.mapRingHom ℤ v.toRingHom x) := by
  have he : p.toRingHom.comp (evaluateUnit H z).toRingHom =
      (evaluateUnit H (Units.map p.toRingHom.toMonoidHom z)).toRingHom.comp
        (AddMonoidAlgebra.mapRingHom ℤ v.toRingHom) := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro a
      change p (evaluateUnit H z (algebraMap H _ a)) =
        evaluateUnit H _ (AddMonoidAlgebra.mapRingHom ℤ v.toRingHom (.single 0 a))
      rw [AlgHom.commutes, hp, AddMonoidAlgebra.mapRingHom_single]
      exact ((evaluateUnit H _).commutes (v a)).symm
    · intro m
      change p (evaluateUnit H z (.single m 1)) =
        evaluateUnit H _ (AddMonoidAlgebra.mapRingHom ℤ v.toRingHom (.single m 1))
      rw [AddMonoidAlgebra.mapRingHom_single, map_one, evaluate_axis, evaluate_axis,
        ← map_zpow]
      rfl
  exact DFunLike.congr_fun he x

theorem move_letter (u u' : E →ₐ[F] H) (f f' : M →+ ℤ)
    (hu : v.comp u' = u)
    (hf : ∀ a, AddMonoidAlgebra.mapRingHom ℤ v.toRingHom (atLabel e f' a) = atLabel e f a) :
    pushPoint (Algebra.TensorProduct.map v (AlgHom.id F S)) (onePoint e f' (sheetUnit W u')) =
      onePoint e f (sheetUnit W u) := by
  let p := Algebra.TensorProduct.map v (AlgHom.id F S)
  have hp (a) : p (algebraMap H (H ⊗[F] S) a) = algebraMap H _ (v a) := by
    change p (a ⊗ₜ[F] (1 : S)) = _
    rw [show p = Algebra.TensorProduct.map v (AlgHom.id F S) from rfl,
      Algebra.TensorProduct.map_tmul, map_one]
    rfl
  have hs : Units.map p.toRingHom.toMonoidHom (sheetUnit W u') = sheetUnit W u := by
    apply Units.ext
    change (p.comp (Algebra.TensorProduct.map u' (AlgHom.id F S))) W.universal.val =
      Algebra.TensorProduct.map u (AlgHom.id F S) W.universal.val
    dsimp only [p]
    rw [← Algebra.TensorProduct.map_comp, hu, AlgHom.id_comp]
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  change p ((onePoint e f' (sheetUnit W u')).ofConv a) = _
  rw [onePoint_apply, onePoint_apply, move_eval v p hp, hf, hs]

end

variable [IsCocomm F A] {n : ℕ} (u : Fin n → E →ₐ[F] H) (f : Fin n → M →+ ℤ)

def upstairs : WithConv (A →ₐ[F] H ⊗[F] S) :=
  ∏ i, onePoint e (f i) (sheetUnit W (u i))

theorem read_upstairs (x : M) :
    reading e x (upstairs W e u f) = ∏ i, ((sheetUnit W (u i)) ^ f i x).val := by
  rw [upstairs, map_prod]
  exact Finset.prod_congr rfl fun i _ => read_onePoint _ _ _ _

def Over (μ : A →ₐ[F] S) : Prop :=
  ∀ a, (1 : H) ⊗ₜ[F] μ a = (upstairs W e u f).ofConv a

theorem generic_arrow
    (inv : ∀ z : H, (∀ v : H →ₐ[F] H, v z = z) → ∃ y : F, algebraMap F H y = z)
    (move : ∀ v : H →ₐ[F] H, ∃ g : Equiv.Perm (Fin n), ∀ i,
      v.comp (u (g i)) = u i ∧
      ∀ a, AddMonoidAlgebra.mapRingHom ℤ v.toRingHom (atLabel e (f (g i)) a) =
        atLabel e (f i) a) :
    ∃! μ, Over W e u f μ := by
  apply descend _ _ inv
  intro v a
  obtain ⟨g, hg⟩ := move v
  have eq : pushPoint (Algebra.TensorProduct.map v (AlgHom.id F S)) (upstairs W e u f) =
      upstairs W e u f := by
    rw [upstairs, map_prod]
    exact (Fintype.prod_equiv g _ _ fun i =>
      (move_letter W e v _ _ _ _ (hg i).1 (hg i).2).symm).symm
  exact congrArg (fun x => x.ofConv a) eq

theorem generic_monomial (μ : A →ₐ[F] S) (hμ : Over W e u f μ) (x : M) :
    Algebra.TensorProduct.map (AlgHom.id H H) μ (e (.single x 1)) =
      ∏ i, ((sheetUnit W (u i)) ^ f i x).val := by
  have eq : Algebra.TensorProduct.map (AlgHom.id H H) μ =
      AlgHom.liftEquiv F H A _ (upstairs W e u f).ofConv := by
    apply (AlgHom.liftEquiv F H A _).symm.injective
    rw [Equiv.symm_apply_apply]
    apply AlgHom.ext
    intro a
    rw [AlgHom.liftEquiv_symm_apply, Algebra.TensorProduct.map_tmul, map_one, hμ]
  rw [eq]
  exact read_upstairs W e u f x

end Liu1912.Arrow
