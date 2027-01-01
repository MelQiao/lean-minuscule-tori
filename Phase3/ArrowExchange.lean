module

public import ArrowBranchSquare

/-! Adversarial check at every branch. Interchanging the two
sheets of a moving pair can preserve all divisor and quotient tests
while changing a character of the point before quotienting. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open Quadratic Branch FreeAbelianGroup
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {n r : ℕ} [NeZero n] {k : ℤ} {B : Table n r k} (b : Branch B)

theorem detects_pair (F : Frame B b.s) :
    ∃ (j : Fin n) (χ : characters B), evaluate j χ = 1 ∧ evaluate (b.s j) χ = 0 := by
  obtain ⟨x, hx⟩ := Fibre.Affine.reflection_moves b
  have hm : ∃ i, F.t i ≠ i := by
    by_contra! h
    have ha (χ : characters B) : b.act χ = χ := by
      apply F.separate
      intro i
      rw [act_eval, F.perm, h]
    have hz : B.data.value (of (b.s x) - of x) = 0 := by
      rw [← separate]
      intro χ
      rw [map_sub, sub_eq_zero]
      exact (act_eval b χ x).symm.trans (congrArg (evaluate x) (ha χ))
    rw [map_sub, sub_eq_zero, Data.value_of, Data.value_of] at hz
    exact hx (B.distinct _ _ (congrFun hz))
  obtain ⟨i, hi⟩ := hm
  exact ⟨F.e i, F.d i, by rw [F.dual, ite_eq_left rfl], by rw [F.perm, F.dual, ite_eq_right (Ne.symm hi)]⟩

theorem twist_distinguishes : disc.u ≠ disc.sigma disc.u := by
  intro he
  have h := congrArg (fun z : U => z.toMul.val.coeff 1) he
  change (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff 1 =
    (twist (HahnSeries.single (1 : ℤ) (1 : ℂ))).coeff 1 at h
  rw [twist_coeff, HahnSeries.coeff_single_same, zpow_one, mul_one] at h
  norm_num at h

theorem read_axis {V : Type} [AddCommGroup V] (D : Disc V) (j : Fin n) (χ : characters B) :
    (b.image D j).val χ = evaluate j χ • D.u + evaluate (b.s j) χ • D.sigma D.u := by
  change (∑ i, evaluate i χ • b.param D j i) = _
  simp only [param, smul_add, smul_ite, smul_zero, Finset.sum_add_distrib]
  simp

variable {A R P : Type} [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
  [AddCommGroup P] {T : AffineTorus b A P} {S : Source b R}

theorem swap_test (J : Transfer T S) (F : Frame B b.s) :
    ∃ (p q : R →ₐ[K] K) (j : Fin n), b.s j ≠ j ∧
      S.tuple p = b.param disc j ∧ S.tuple q = b.param disc (b.s j) ∧
      (∀ i, ord (S.tuple p i) = ord (S.tuple q i)) ∧
      QuotientAddGroup.mk' T.integral (J.onPoints p) =
        QuotientAddGroup.mk' T.integral (J.onPoints q) ∧
      J.onPoints p ≠ J.onPoints q := by
  obtain ⟨j, χ, hj, hj'⟩ := detects_pair b F
  obtain ⟨p, hp⟩ := S.all_tuples _ (b.equivariant disc j)
  obtain ⟨q, hq⟩ := S.all_tuples _ (b.equivariant disc (b.s j))
  have he (a : R →ₐ[K] K) (i) (hi : S.tuple a = b.param disc i) :
      T.identify (J.onPoints a) = b.image disc i := by
    rw [J.product_formula]
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro m
    change (∑ j, evaluate j m • S.tuple a j) = ∑ j, evaluate j m • b.param disc i j
    rw [hi]
  refine ⟨p, q, j, ?_, hp, hq, ?_, ?_, ?_⟩
  · intro h
    rw [h, hj] at hj'
    exact one_ne_zero hj'
  · intro i
    change disc.ord _ = disc.ord _
    rw [hp, hq, param_order, param_order, (b.proj_eq (b.s j) j).mpr (.inr rfl)]
  · apply T.quotient.injective
    rw [T.quotient_mk, T.quotient_mk, he p _ hp, he q _ hq, reduce_eq]
    funext m
    rw [image_order, image_order, b.inv, add_comm]
  · intro eq
    have h := (he p _ hp).symm.trans ((congrArg T.identify eq).trans (he q _ hq))
    have ht := congrArg (fun a : b.torus disc => a.val χ) h
    change (b.image disc j).val χ = (b.image disc (b.s j)).val χ at ht
    rw [read_axis, read_axis, b.inv, hj, hj', one_smul, zero_smul, add_zero, zero_smul,
      one_smul, zero_add] at ht
    exact twist_distinguishes ht

end Liu1912.Arrow
