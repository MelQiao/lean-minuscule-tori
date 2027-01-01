module

public import CurveDiscriminant

/-! The unique pair of opposite roots at the branch, including
their individual orders in the completed upper stalk. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open Finset Function CurveScheme Quadratic PowerSeries

variable {R : Type} [Fintype R]

theorem pair_sum (w : R → ℕ) (h : ∑ b, w b = 2)
    (a b : R) (hab : a ≠ b) (ha : 0 < w a) (hb : w b = w a) :
    w a = 1 ∧ ∀ c, c ≠ a → c ≠ b → w c = 0 := by
  classical
  have h₁ : ∑ c ∈ ({a, b} : Finset R), w c = w a + w a := by
    rw [sum_pair hab, hb]
  have hle := sum_le_sum_of_subset (f := w) (subset_univ {a, b})
  rw [h₁, h] at hle
  refine ⟨by omega, fun c hca hcb => ?_⟩
  have hle' := sum_le_sum_of_subset (f := w) (subset_univ (insert c {a, b}))
  rw [sum_insert (by simp [hca, hcb]), h₁, h] at hle'
  omega

variable {G : Type} [Group G] [MulAction G R] {l : ℕ} {simple : Fin l → G}
  (D : Roots R simple) (r : R → O)
  (hlin : ∀ k, (fun b => coeff k (r b)) ∈ space D.relations)

include hlin in
theorem Roots.negative_series (a : R) : r (D.s a • a) = -r a := by
  ext k
  rw [map_neg]
  exact D.opposite a _ (hlin k)

include hlin in
theorem Roots.only_pair (h : ∏ b, r b = X ^ 2) (a : R) (ha : coeff 0 (r a) = 0) :
    D.s a • a ≠ a ∧ r (D.s a • a) = -r a ∧
    (r a).order = 1 ∧ (r (D.s a • a)).order = 1 ∧
    ∀ b, b ≠ a → b ≠ D.s a • a → IsUnit (r b) := by
  obtain ⟨hn, total⟩ := root_orders r h
  have hn' := D.negative_series r hlin a
  have ne : D.s a • a ≠ a := by
    intro eq
    rw [eq] at hn'
    have h' := congrArg (coeff (r a).order.toNat) hn'
    rw [map_neg] at h'
    exact mul_ne_zero (two_ne_zero (α := ℂ)) (coeff_order (hn a))
      (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h')
  let w := fun b => (r b).order.toNat
  have hw (b) : (r b).order = ↑(w b) :=
    (ENat.natCast_toNat (mt order_eq_top.mp (hn b))).symm
  have ha' : 0 < w a := by
    rw [coeff_zero_eq_constantCoeff, ← order_ne_zero_iff_constCoeff_eq_zero,
      hw, Nat.cast_ne_zero] at ha
    exact Nat.pos_of_ne_zero ha
  obtain ⟨e, others⟩ := pair_sum w total a _ ne.symm ha' (by unfold w; rw [hn', order_neg])
  have e' : (r a).order = 1 := by rw [hw, e, Nat.cast_one]
  refine ⟨ne, hn', e', by rw [hn', order_neg, e'], fun b h₁ h₂ => ?_⟩
  rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  intro hc
  have hb := order_ne_zero_iff_constCoeff_eq_zero.mpr hc
  exact hb (by rw [hw, others b h₁ h₂, Nat.cast_zero])

end Liu1912.Cartan
