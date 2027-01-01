module

public import CurveRootSigns

/-! A finite order symmetry preserving the chosen signs on the
vanishing roots admits a fixed regular vector. Applied to a frame with
free Weyl action on the regular locus, this forces the symmetry to be 1. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open Function Finset

theorem sum_positive_ne_zero (n : ℕ) (hn : 0 < n) (f : ℕ → ℂ)
    (hf : ∀ i < n, Positive (f i)) : ∑ i ∈ range n, f i ≠ 0 := by
  by_cases h : ∃ i ∈ range n, 0 < (f i).im
  · have hi : 0 < (∑ i ∈ range n, f i).im := by
      rw [Complex.im_sum]
      apply sum_pos' _ h
      intro i hi
      rcases hf i (mem_range.mp hi) with p | p
      · exact p.le
      · rw [p, Complex.one_im]
    exact fun e => (ne_of_gt hi) (by rw [e, Complex.zero_im])
  · push Not at h
    have e : ∑ i ∈ range n, f i = ∑ _i ∈ range n, (1 : ℂ) :=
      sum_congr rfl (fun i hi => (hf i (mem_range.mp hi)).resolve_left (not_lt.mpr (h i hi)))
    rw [e]
    simpa using (show (n : ℂ) ≠ 0 by exact_mod_cast hn.ne')

variable {R : Type} (p : R → R) (n : ℕ) (hn : 0 < n) (hper : ∀ b, p^[n] b = b)
    (u z : R → ℂ) (hu : ∀ b, u (p b) = u b)
    (hs : ∀ b, u b = 0 → Positive (z b) ∨ Positive (-(z b)))
    (hp : ∀ b, u b = 0 → Positive (z b) → Positive (z (p b)))

include hn hper hu hs hp in
theorem orbit_sum (b : R) (hb : u b = 0) : ∑ i ∈ range n, z (p^[i] b) ≠ 0 := by
  have fixed (i : ℕ) : u (p^[i] b) = 0 := by
    induction i with
    | zero => exact hb
    | succ i ih => rw [iterate_succ_apply', hu, ih]
  have move (i j : ℕ) (h : Positive (z (p^[i] b))) : Positive (z (p^[i + j] b)) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      rw [Nat.add_succ, iterate_succ_apply']
      exact hp _ (fixed _) ih
  by_cases h : Positive (z b)
  · apply sum_positive_ne_zero n hn
    intro i _
    simpa only [zero_add] using move 0 i h
  · have neg (i) (hi : i < n) : Positive (-z (p^[i] b)) := by
      apply (hs _ (fixed i)).resolve_left
      intro v
      have e := move i (n - i) v
      rw [Nat.add_sub_of_le hi.le, hper] at e
      exact h e
    have e := sum_positive_ne_zero n hn _ neg
    rwa [sum_neg_distrib, neg_ne_zero] at e

variable [Finite R] (A : Submodule ℂ (R → ℂ))
    (huA : u ∈ A) (hzA : z ∈ A) (stable : ∀ x ∈ A, (fun b => x (p b)) ∈ A)

include hn hper hu hs hp huA hzA stable in
theorem fixed_regular :
    ∃ x ∈ A, (∀ b, x b ≠ 0) ∧ ∀ b, x (p b) = x b := by
  let v (i : ℕ) := fun b => z (p^[i] b)
  have mem (i) : v i ∈ A := by
    induction i with
    | zero => exact hzA
    | succ i ih => exact stable (v i) ih
  let w := ∑ i ∈ range n, v i
  have hw : w ∈ A := A.sum_mem fun i _ => mem i
  have hw0 (b) (hb : u b = 0) : w b ≠ 0 := by
    unfold w
    rw [Finset.sum_apply (M := fun _ : R => ℂ) b _ v]
    exact orbit_sum p n hn hper u z hu hs hp b hb
  have hw' (b) : w (p b) = w b := by
    unfold w
    rw [Finset.sum_apply (M := fun _ : R => ℂ) (p b) _ v, Finset.sum_apply (M := fun _ : R => ℂ) b _ v]
    have eq := (sum_range_succ' (fun i => z (p^[i] b)) n).symm.trans
      (sum_range_succ (fun i => z (p^[i] b)) n)
    simp only [hper, iterate_zero_apply] at eq
    exact add_right_cancel eq
  obtain ⟨c, hc⟩ := (Set.finite_range (fun b => -w b / u b)).exists_notMem
  refine ⟨w + c • u, A.add_mem hw (A.smul_mem c huA), fun b he => ?_, fun b => ?_⟩
  · change w b + c * u b = 0 at he
    by_cases hb : u b = 0
    · exact hw0 b hb (by simpa only [hb, mul_zero, add_zero] using he)
    · apply hc
      exact ⟨b, (div_eq_iff hb).mpr (eq_neg_of_add_eq_zero_right he).symm⟩
  · simp only [Pi.add_apply, Pi.smul_apply, hu, hw']

end Liu1912.Cartan
