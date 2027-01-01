module

public import CurveRootSigns
public import CurveRootCycle

/-! In the vanishing orbit the sign of a root depends on the first
nonzero coefficient relative to a fixed root. Correcting a turn by
the reflection in that root preserves all the chosen signs. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open Function Finset PowerSeries Quadratic CurveScheme

variable {R : Type} {m : ℕ} (hm : 0 < m) (p : R → R) (a : R) (vanish : R → Prop)
  (z : R → ℂ) (hz : ∀ i, z (p^[i] a) = turn m ^ i)
  (ho : ∀ b, vanish b → ∃ i < m, p^[i] a = b)
  (s : R → R) (hss : Involutive s) (ha : vanish (s a)) (hneg : z (s a) = -1)
  (hs : ∀ b, (z (s b)).im = (z b).im)

include hm hz ho hss ha hneg hs in
theorem wall_signs :
    1 < m ∧
    (∀ b, vanish b → Positive (z b) ∨ Positive (-(z b))) ∧
    ∀ b, vanish b → Positive (z b) → Positive (z (s (p b))) := by
  obtain ⟨d, hd, ed⟩ := ho _ ha
  have hturn := (hz d).symm.trans ((congrArg z ed).trans hneg)
  obtain ⟨hd', rfl⟩ := turn_even hm hd hturn
  refine ⟨by omega, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := ho b hb
    rw [hz]
    exact (turn_sign hturn hi).2
  · intro b hb hpos
    obtain ⟨i, hi, rfl⟩ := ho b hb
    rw [hz] at hpos
    rw [← iterate_succ_apply' p i a]
    rcases turn_next hturn hi hpos with h | h
    · left
      rw [hs, hz]
      exact h
    · right
      rw [show i.succ = d from h, ed, hss]
      simpa only [iterate_zero_apply, pow_zero] using hz 0

variable [Fintype R] {e : ℕ}
  (he : 0 < e) (hp : Injective p) (r : R → O)
  (h : ∏ b, r b = X ^ e) (hr : ∀ b, r (p b) = rescale (turn e) (r b))

include he hp h hr in
theorem leading_polygon :
    ∃ (a : R) (k m : ℕ), 0 < k ∧ 0 < m ∧ k * m = e ∧ coeff 0 (r a) = 0 ∧
      coeff k (r a) ≠ 0 ∧
      (∀ i, coeff k (r (p^[i] a)) / coeff k (r a) = turn m ^ i) ∧
      (∀ b, coeff 0 (r b) = 0 → ∃ i < m, p^[i] a = b) := by
  obtain ⟨b, k, n, hk, hn, rfl, hb, hc, H⟩ := vanishing_orbit he p hp r h hr
  refine ⟨b, k, n, hk, hn, rfl, hb, hc, fun i => ?_, H⟩
  rw [rotate_coeff p r hr, pow_mul, turn_reduce hk hn, mul_div_cancel_right₀ _ hc]

end Liu1912.Cartan
