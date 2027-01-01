module

public import CurveRotation

/-! Signs on a single orbit of vanishing roots. Normalize the leading
coefficient at the chosen root to 1. One positive turn then crosses
exactly the wall containing 1 and -1. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open CurveScheme

theorem turn_reduce {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    turn (k * m) ^ k = turn m := by
  unfold turn
  rw [← Complex.exp_nat_mul, Nat.cast_mul]
  congr 1
  have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

theorem turn_even {m i : ℕ} (hm : 0 < m) (hi : i < m) (h : turn m ^ i = -1) :
    0 < i ∧ m = 2 * i := by
  have hi' : 0 < i := Nat.pos_of_ne_zero (fun e => by
    rw [e, pow_zero] at h
    have h' := congrArg Complex.re h
    norm_num at h')
  have hd := (primitive_turn hm).dvd_of_pow_eq_one (i * 2)
    (by rw [pow_mul, h]; norm_num)
  have le := Nat.le_of_dvd (Nat.mul_pos hi' (by decide)) hd
  refine ⟨hi', ?_⟩
  have hd' : m ∣ i * 2 - m := Nat.dvd_sub hd dvd_rfl
  by_contra hne
  have := Nat.le_of_dvd (show 0 < i * 2 - m by omega) hd'
  omega

/-- Restricted to the unit circle, pick one member of each opposite pair. -/
def Positive (z : ℂ) : Prop := 0 < z.im ∨ z = 1

theorem Positive.not_neg {z : ℂ} (h : Positive z) : ¬Positive (-z) := by
  rcases h with h | rfl
  · rintro (e | e)
    · rw [Complex.neg_im] at e; linarith
    · have := congrArg Complex.im e
      rw [Complex.neg_im, Complex.one_im] at this
      linarith
  · simp only [Positive, Complex.neg_im, Complex.one_im, neg_zero, lt_self_iff_false, false_or]
    intro e
    have h' := congrArg Complex.re e
    norm_num at h'

theorem turn_upper {d i : ℕ} (hi : 0 < i) (h : i < d) :
    0 < (turn (2 * d) ^ i).im := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (hi.trans h).ne'
  have e : turn (2 * d) ^ i = Complex.exp (((i * Real.pi / d : ℝ) : ℂ) * Complex.I) := by
    unfold turn
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [e, Complex.exp_ofReal_mul_I_im]
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos (by exact_mod_cast hi) Real.pi_pos) (by exact_mod_cast hi.trans h)
  · rw [div_lt_iff₀ (show (0 : ℝ) < d by exact_mod_cast hi.trans h), mul_comm]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast h) Real.pi_pos

theorem turn_sign {d : ℕ} (h : turn (2 * d) ^ d = -1) {i : ℕ} (hi : i < 2 * d) :
    (Positive (turn (2 * d) ^ i) ↔ i < d) ∧
      (Positive (turn (2 * d) ^ i) ∨ Positive (-(turn (2 * d) ^ i))) := by
  have up (j : ℕ) (hj : j < d) : Positive (turn (2 * d) ^ j) := by
    rcases j.eq_zero_or_pos with rfl | h'
    · exact .inr (pow_zero _)
    · exact .inl (turn_upper h' hj)
  by_cases hl : i < d
  · exact ⟨iff_of_true (up i hl) hl, .inl (up i hl)⟩
  · have neg : Positive (-(turn (2 * d) ^ i)) := by
      have eq : turn (2 * d) ^ i = -(turn (2 * d) ^ (i - d)) := by
        calc
          _ = turn (2 * d) ^ (d + (i - d)) := by rw [Nat.add_sub_of_le (le_of_not_gt hl)]
          _ = _ := by rw [pow_add, h, neg_one_mul]
      rw [eq, neg_neg]
      exact up _ (by omega)
    exact ⟨iff_of_false (by simpa only [neg_neg] using neg.not_neg) hl, .inr neg⟩

theorem turn_next {d : ℕ} (h : turn (2 * d) ^ d = -1) {i : ℕ} (hi : i < 2 * d)
    (hp : Positive (turn (2 * d) ^ i)) :
    0 < (turn (2 * d) ^ (i + 1)).im ∨ i + 1 = d := by
  have := (turn_sign h hi).1.mp hp
  rcases lt_or_eq_of_le (show i + 1 ≤ d by omega) with h' | h'
  · exact .inl (turn_upper (by omega) h')
  · exact .inr h'

end Liu1912.Cartan
