module

public import Laurent
public import Mathlib.Algebra.Field.Subfield.Basic

/-! The fixed field of the sign involution on complex Laurent series.
The source and target of base change use the same series type, with
parameters t and u respectively. -/

@[expose] public section
noncomputable section
namespace Liu1912
namespace Quadratic
open HahnSeries

def twistEquiv : L ≃+* L where
  toFun := twist
  invFun := twist
  left_inv := twist_twice
  right_inv := twist_twice
  map_mul' := twist_mul
  map_add' f g := by
    apply HahnSeries.ext
    funext i
    rw [twist_coeff, coeff_add, coeff_add, twist_coeff, twist_coeff, mul_add]

def doubleIndex : ℤ →+ ℤ :=
  AddMonoidHom.mk' (fun i => i + i) (fun _ _ => by omega)

/-- Substitution t ↦ u², including Laurent series with poles. -/
def baseChange : L →+* L :=
  embDomainRingHom doubleIndex
    (by intro i j h; change i + i = j + j at h; omega)
    (by intro i j; change i + i ≤ j + j ↔ i ≤ j; omega)

theorem baseChange_injective : Function.Injective baseChange :=
  baseChange.injective

theorem baseChange_C (z : ℂ) : baseChange (C z) = C z :=
  embDomainRingHom_C

theorem baseChange_u : baseChange u.toMul.val = u.toMul.val ^ 2 := by
  let x : L := single (1 : ℤ) (1 : ℂ)
  change baseChange (single (1 : ℤ) (1 : ℂ)) = x ^ 2
  rw [baseChange, embDomainRingHom_apply, embDomain_single, pow_two]
  unfold x
  rw [single_mul_single, one_mul]
  rfl

theorem baseChange_coeff (f : L) (i : ℤ) : (baseChange f).coeff (i + i) = f.coeff i := by
  rw [baseChange, embDomainRingHom_apply]
  exact embDomain_coeff (a := i)

theorem baseChange_coeff_of_not_even (f : L) {i : ℤ} (hi : ¬ Even i) :
    (baseChange f).coeff i = 0 := by
  rw [baseChange, embDomainRingHom_apply]
  apply embDomain_of_notMem_range
  rintro ⟨j, rfl⟩
  exact hi ⟨j, rfl⟩

theorem order_baseChange (f : L) : (baseChange f).order = 2 * f.order := by
  by_cases h : f = 0
  · simp [h]
  have hn := (map_ne_zero_iff baseChange baseChange_injective).mpr h
  apply WithTop.coe_inj.mp
  rw [order_eq_orderTop_of_ne_zero hn, baseChange, embDomainRingHom_apply,
    orderTop_embDomain, ← order_eq_orderTop_of_ne_zero h, WithTop.map_coe, two_mul]
  rfl

/-- Read off the even coefficients. The support remains bounded below
because it is contained in the image of the support under floor division by two. -/
def evenPart (f : L) : L where
  coeff i := f.coeff (i + i)
  isPWO_support' := by
    have hm : Monotone (fun i : ℤ => i / 2) := by intro i j hij; dsimp; omega
    apply (f.isPWO_support.image_of_monotone hm).mono
    intro i hi
    exact ⟨i + i, hi, by dsimp; omega⟩

theorem fixed_iff (f : L) : twist f = f ↔ ∃ g : L, baseChange g = f := by
  constructor
  · intro h
    refine ⟨evenPart f, HahnSeries.ext ?_⟩
    funext i
    by_cases hi : Even i
    · obtain ⟨j, rfl⟩ := hi
      exact baseChange_coeff (evenPart f) j
    · have he := congrArg (fun g : L => g.coeff i) h
      change (twist f).coeff i = f.coeff i at he
      rw [twist_coeff, (Int.not_even_iff_odd.mp hi).neg_one_zpow, neg_one_mul] at he
      rw [baseChange_coeff_of_not_even _ hi, neg_eq_self.mp he]
  · rintro ⟨g, rfl⟩
    apply HahnSeries.ext
    funext i
    rw [twist_coeff]
    by_cases hi : Even i
    · rw [hi.neg_one_zpow, one_mul]
    · rw [baseChange_coeff_of_not_even _ hi, mul_zero]

theorem fixed_field :
    RingHom.eqLocusField twistEquiv.toRingHom (RingHom.id L) = baseChange.fieldRange := by
  apply SetLike.ext
  exact fixed_iff

end Quadratic
end Liu1912
