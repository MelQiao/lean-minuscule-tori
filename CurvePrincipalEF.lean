module

public import CurvePrincipalTriple

/-! Set-up 19.1(b)(i). On a strictly positive grade ad(e)ad(f)
is injective. Otherwise the raising operator produces eigenvectors
of arbitrarily large weight. The induction tracks a nonnegative
integer coefficient instead of choosing a decomposition into
irreducible sl₂-modules. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Principal
open Module LieAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
    {h e f : L} (he : ⁅h, e⁆ = e) (hf : ⁅h, f⁆ = -f)
    (hef : ⁅e, f⁆ = (2 : ℂ) • h)

include he in
theorem grade_up {x : L} {j : ℕ} (hx : ⁅h, x⁆ = (j : ℂ) • x) :
    ⁅h, ⁅e, x⁆⁆ = ((j + 1 : ℕ) : ℂ) • ⁅e, x⁆ := by
  rw [leibniz_lie, he, hx, lie_smul, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]

include hf in
theorem grade_down {x : L} {j : ℕ} (hx : ⁅h, x⁆ = ((j + 1 : ℕ) : ℂ) • x) :
    ⁅h, ⁅f, x⁆⁆ = (j : ℂ) • ⁅f, x⁆ := by
  rw [leibniz_lie, hf, hx, neg_lie, lie_smul, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
    add_comm ((j : ℂ) • ⁅f, x⁆), neg_add_cancel_left]

include he hef in
theorem ef_zero [Module.Finite ℂ L] {n : ℕ} (hn : 0 < n) {v : L}
    (hv : ⁅h, v⁆ = (n : ℂ) • v) (kill : ⁅e, ⁅f, v⁆⁆ = 0) : v = 0 := by
  by_contra hne
  have chain (m : ℕ) : ∃ (x : L) (k : ℕ), x ≠ 0 ∧
      ⁅h, x⁆ = ((n + m : ℕ) : ℂ) • x ∧ ⁅e, ⁅f, x⁆⁆ = -(k : ℂ) • x := by
    induction m with
    | zero => exact ⟨v, 0, hne, hv, by simp [kill]⟩
    | succ m ih =>
      obtain ⟨x, k, hx, wt, val⟩ := ih
      let l := k + 2 * (n + m)
      have eq : ⁅f, ⁅e, x⁆⁆ = -(l : ℂ) • x := by
        rw [eq_sub_of_add_eq' (leibniz_lie e f x).symm, val, hef, smul_lie, wt, smul_smul,
          ← sub_smul]
        congr 1
        simp only [l, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
      refine ⟨⁅e, x⁆, l, ?_, grade_up he wt, ?_⟩
      · have pos : 0 < l := by unfold l; omega
        intro zero
        rw [zero, lie_zero] at eq
        exact smul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr pos.ne')) hx eq.symm
      · rw [eq, lie_smul]
  have ev (m : ℕ) : (ad ℂ L h).HasEigenvalue ((n + m : ℕ) : ℂ) := by
    obtain ⟨x, _, hx, wt, _⟩ := chain m
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (x := x) ⟨Module.End.mem_eigenspace_iff.mpr wt, hx⟩
  let a : ℕ → (ad ℂ L h).Eigenvalues := fun m => ⟨_, ev m⟩
  have inj : Function.Injective a := fun _ _ eq =>
    Nat.add_left_cancel (Nat.cast_injective (R := ℂ) (congrArg Subtype.val eq))
  exact Infinite.not_finite (Finite.of_injective a inj)

end Liu1912.Cartan.Based.Principal

