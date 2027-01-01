module

public import CurveRotation
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! A simple discriminant forces all vanishing roots into one cycle.
In a tame coordinate a cycle of length m and order k contributes m k,
divisible by the ramification index. This uses all roots, not one sign. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open Function Finset PowerSeries Quadratic CurveScheme

variable {R : Type} [Fintype R] {e : ℕ}

theorem one_cycle (p : R → R) (hp : Injective p)
    (wt : R → ℕ) (hw : ∀ b, wt (p b) = wt b) (total : ∑ b, wt b = e)
    (a : R) (ha : 0 < wt a) (hd : ∀ m : ℕ, p^[m] a = a → e ∣ wt a * m) :
    let m := minimalPeriod p a
    0 < m ∧ wt a * m = e ∧ ∀ b, 0 < wt b → ∃ i < m, p^[i] a = b := by
  classical
  let m := minimalPeriod p a
  have hm : 0 < m := minimalPeriod_pos_of_mem_periodicPts (hp.mem_periodicPts a)
  have le : e ≤ wt a * m :=
    Nat.le_of_dvd (Nat.mul_pos ha hm) (hd m iterate_minimalPeriod)
  let t := (range m).image (fun i => p^[i] a)
  have eq : ∑ b ∈ t, wt b = wt a * m := by
    have hi : Set.InjOn (fun i => p^[i] a) (↑(range m) : Set ℕ) := by
      simpa only [coe_range] using (iterate_injOn_Iio_minimalPeriod (f := p) (x := a))
    have hw' (i : ℕ) : wt (p^[i] a) = wt a := by
      induction i with
      | zero => rfl
      | succ i ih => rw [iterate_succ_apply', hw, ih]
    unfold t
    rw [sum_image hi]
    simp [hw', mul_comm]
  have he : wt a * m = e := by
    have hle := sum_le_sum_of_subset (f := wt) (subset_univ t)
    rw [eq, total] at hle
    exact le_antisymm hle le
  refine ⟨hm, he, fun b hb => ?_⟩
  have hb' : b ∈ t := by
    by_contra h
    have h' := sum_le_sum_of_subset (f := wt) (subset_univ (insert b t))
    rw [sum_insert h, eq, he, total] at h'
    omega
  simpa only [t, mem_image, mem_range] using hb'

theorem root_orders (r : R → O) (h : ∏ b, r b = X ^ e) :
    (∀ b, r b ≠ 0) ∧ ∑ b, (r b).order.toNat = e := by
  have hn (b : R) : r b ≠ 0 := by
    have ht : ∏ b, r b ≠ 0 := h.symm ▸ pow_ne_zero e (X_ne_zero (R := ℂ))
    exact prod_ne_zero_iff.mp ht b (mem_univ b)
  refine ⟨hn, ENat.natCast_inj.mp ?_⟩
  rw [Nat.cast_sum]
  have he := congrArg order h
  rw [order_prod, order_X_pow] at he
  exact (sum_congr rfl (fun b _ => ENat.natCast_toNat (mt order_eq_top.mp (hn b)))).trans he

theorem order_rescale {z : ℂ} (hz : z ≠ 0) {v : O} (hv : v ≠ 0) :
    (rescale z v).order = v.order := by
  have ho := (ENat.natCast_toNat (mt order_eq_top.mp hv)).symm
  obtain ⟨h, h'⟩ := order_eq_nat.mp ho
  refine (order_eq_nat.mpr ⟨?_, fun i hi => ?_⟩).trans ho.symm
  · rw [coeff_rescale]; exact mul_ne_zero (pow_ne_zero _ hz) h
  · rw [coeff_rescale, h' i hi, mul_zero]

variable (he : 0 < e) (p : R → R) (hp : Injective p) (r : R → O)
  (h : ∏ b, r b = X ^ e) (hr : ∀ b, r (p b) = rescale (turn e) (r b))

omit [Fintype R] in
include hr in
theorem rotate_coeff (a : R) (k i : ℕ) :
    coeff k (r (p^[i] a)) = turn e ^ (k * i) * coeff k (r a) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply', hr, coeff_rescale, ih, Nat.mul_succ, add_comm, pow_add, mul_assoc]

include he hp h hr in
theorem vanishing_orbit :
    ∃ (a : R) (k m : ℕ), 0 < k ∧ 0 < m ∧ k * m = e ∧ coeff 0 (r a) = 0 ∧
      coeff k (r a) ≠ 0 ∧ ∀ b, coeff 0 (r b) = 0 → ∃ i < m, p^[i] a = b := by
  have ht := primitive_turn he
  obtain ⟨hn, total⟩ := root_orders r h
  let wt := fun b => (r b).order.toNat
  have hwt (b) : (r b).order = ↑(wt b) :=
    (ENat.natCast_toNat (mt order_eq_top.mp (hn b))).symm
  have flag (b) : coeff 0 (r b) = 0 ↔ 0 < wt b := by
    rw [coeff_zero_eq_constantCoeff, ← order_ne_zero_iff_constCoeff_eq_zero,
      hwt, Nat.cast_ne_zero, Nat.pos_iff_ne_zero]
  obtain ⟨a, ha⟩ : ∃ a, 0 < wt a := by
    by_contra! h'
    have hz : ∑ b, wt b = 0 := sum_eq_zero (fun b _ => Nat.eq_zero_of_le_zero (h' b))
    exact he.ne' (total.symm.trans hz)
  have hor (b) : wt (p b) = wt b := by
    unfold wt
    rw [hr, order_rescale (ht.ne_zero he.ne') (hn b)]
  have hk := (order_eq_nat.mp (hwt a)).1
  have hd (i : ℕ) (hi : p^[i] a = a) : e ∣ wt a * i := by
    apply ht.dvd_of_pow_eq_one
    have eq := rotate_coeff p r hr a (wt a) i
    rw [hi] at eq
    exact mul_right_cancel₀ hk (eq.symm.trans (one_mul _).symm)
  obtain ⟨hm, eq, H⟩ := one_cycle p hp wt hor total a ha hd
  exact ⟨a, wt a, _, ha, hm, eq, (flag a).mpr ha, hk, fun b hb => H b ((flag b).mp hb)⟩

end Liu1912.Cartan
