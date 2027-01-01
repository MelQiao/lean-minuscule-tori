module

public import ArrowSheets

/-! The descended algebra map is a group morphism on all test
algebras. Its effect on basis cocharacters is proved in H[ℤ]. -/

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
  (e : AddMonoidAlgebra H M ≃ₐc[H] H ⊗[F] A) [IsCocomm F A]
  {n : ℕ} (u : Fin n → E →ₐ[F] H) (f : Fin n → M →+ ℤ) (μ : A →ₐ[F] S)

/-- The group law on the Weil functor comes from multiplication of units. -/
def GroupLaw : Prop :=
  ∀ {D : Type} [CommRing D] [Algebra F D] (p q r : S →ₐ[F] D),
    push F r W.universal = push F p W.universal * push F q W.universal →
    toConv (r.comp μ) = toConv (p.comp μ) * toConv (q.comp μ)

/-- The p. 384 specification on the generic fibre, including all basis
cocharacters of the Weil restriction. No local fields occur. -/
def Defines : Prop :=
  GroupLaw W μ ∧ ∀ i, ∃ δ, BasisAxis W δ u i ∧
    ∀ a, δ (1 ⊗ₜ[F] μ a) = atLabel e (f i) a

section
variable {D : Type} [CommRing D] [Algebra F D] [Algebra H D] [IsScalarTower F H D]
  (hμ : Over W e u f μ)

include hμ in
theorem test_monomial (p : S →ₐ[F] D) (x : M) :
    reading e x (toConv (p.comp μ)) =
      ∏ j, ((project (u j) (push F p W.universal)) ^ f j x).val := by
  let q := AlgHom.liftEquiv F H S D p
  have eq : AlgHom.liftEquiv F H A D (p.comp μ) =
      q.comp (Algebra.TensorProduct.map (AlgHom.id H H) μ) := by
    apply Algebra.TensorProduct.ext'
    intro h a
    rw [AlgHom.liftEquiv_tmul, AlgHom.comp_apply, AlgHom.comp_apply,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact (AlgHom.liftEquiv_tmul p h (μ a)).symm
  change AlgHom.liftEquiv F H A D (p.comp μ) (e (.single x 1)) = _
  rw [eq, AlgHom.comp_apply, generic_monomial W e u f μ hμ, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  have hp := project_sheet W u q i
  rw [show (AlgHom.liftEquiv F H S D).symm q = p from Equiv.symm_apply_apply _ _] at hp
  rw [hp, ← map_zpow]
  rfl

include hμ in
theorem split_law (p q r : S →ₐ[F] D)
    (h : push F r W.universal = push F p W.universal * push F q W.universal) :
    toConv (r.comp μ) = toConv (p.comp μ) * toConv (q.comp μ) := by
  apply readings_ext e
  intro x
  rw [map_mul, test_monomial W e u f μ hμ, test_monomial W e u f μ hμ,
    test_monomial W e u f μ hμ, h, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_mul, mul_zpow]
  rfl

end

variable (hμ : Over W e u f μ)

include hμ in
theorem group_law : GroupLaw W μ := by
  intro D _ _ p q r h
  let k : D →ₐ[F] H ⊗[F] D := Algebra.TensorProduct.includeRight
  have hk (p : S →ₐ[F] D) : push F (k.comp p) W.universal = push F k (push F p W.universal) := by
    apply Units.ext
    change Algebra.TensorProduct.map (AlgHom.id F E) (k.comp p) W.universal.val =
      ((change F E k).comp (change F E p)) W.universal.val
    rw [change, change, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  have hx := split_law W e u f μ hμ (k.comp p) (k.comp q) (k.comp r)
    (by rw [hk, hk, hk, h, map_mul])
  have eq : pushPoint k (toConv (r.comp μ)) =
      pushPoint k (toConv (p.comp μ) * toConv (q.comp μ)) := by
    rw [map_mul]
    exact hx
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  exact one_injective F H D (congrArg (fun z => z.ofConv a) eq)

include hμ in
theorem image_axis (i : Fin n) (δ : H ⊗[F] S →ₐ[H] AddMonoidAlgebra H ℤ)
    (basis : BasisAxis W δ u i) (a : A) :
    δ (1 ⊗ₜ[F] μ a) = atLabel e (f i) a := by
  let p := (AlgHom.liftEquiv F H S _).symm δ
  let z := (AddMonoidAlgebra.of H ℤ).toHomUnits (Multiplicative.ofAdd 1)
  have hz (j) : project (u j) (push F p W.universal) = if j = i then z else 1 := by
    dsimp only [p]
    rw [project_sheet W u δ j]
    apply Units.ext
    change δ (sheet W (u j)) = _
    rw [basis]
    by_cases hj : j = i
    · rw [ite_eq_left hj, ite_eq_left hj]; rfl
    · rw [ite_eq_right hj, ite_eq_right hj]; rfl
  have eq : toConv (p.comp μ) = onePoint e (f i) z := by
    apply readings_ext e
    intro x
    rw [test_monomial W e u f μ hμ, read_onePoint, Finset.prod_eq_single i]
    · rw [hz, ite_eq_left rfl]
    · intro j _ hj
      rw [hz, ite_eq_right hj, one_zpow]; rfl
    · simp
  have he : evaluateUnit H z = AlgHom.id _ _ := by
    apply (AddMonoidAlgebra.lift H _ ℤ).symm.injective
    apply MonoidHom.ext
    intro m
    change evaluateUnit H z (.single m.toAdd 1) = AddMonoidAlgebra.single m.toAdd 1
    rw [evaluate_axis]
    change (((AddMonoidAlgebra.of H ℤ).toHomUnits (Multiplicative.ofAdd 1)) ^ m.toAdd).val = _
    rw [← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_one]
    rfl
  have hp := congrArg (fun z => z.ofConv a) eq
  rw [onePoint_apply, he, AlgHom.id_apply] at hp
  exact hp

end Liu1912.Arrow
