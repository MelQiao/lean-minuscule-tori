module

public import CurvePrincipalSpace

/-! The principal sl₂ triple of Definition 14.1 and its nonzero
raising vector in the first summand. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Principal
open Module LieAlgebra

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsRootSystem] (B : P.Base) {r : ℕ} (ι : Fin r ≃ B.support)
    {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
    (b : LieAlgebra.Basis (Fin r) H)
    [P.IsCrystallographic]
    (matrix : ∀ i j, P.pairingIn ℤ (ι i).val (ι j).val = b.A i j)

include matrix in
theorem raise_grade : ⁅cartan B ι b (grading B), raising B ι b⁆ = raising B ι b := by
  have he (i) := (simple_brackets B ι b matrix i (grading B)).1
  simp only [simple_grade, one_smul] at he
  rw [raising, raiseMap, Module.Basis.constr_apply_fintype, lie_sum]
  simp only [lie_smul, he]

include matrix in
theorem lower_grade : ⁅cartan B ι b (grading B), lowering b⁆ = -lowering b := by
  have hf (i) := (simple_brackets B ι b matrix i (grading B)).2
  simp only [simple_grade, one_smul] at hf
  rw [lowering, lie_sum]
  simp only [hf, Finset.sum_neg_distrib]

include matrix in
theorem principal_sl2 [NeZero r] :
    IsSl2Triple ((2 : ℂ) • cartan B ι b (grading B)) (raising B ι b) (lowering b) where
  h_ne_zero := by
    have hg : grading B ≠ 0 := by
      intro h
      have e := simple_grade B (ι 0)
      rw [h, map_zero] at e
      exact zero_ne_one e
    exact smul_ne_zero two_ne_zero ((map_ne_zero_iff _ (cartan_injective B ι b)).mpr hg)
  lie_e_f := principal_bracket B ι b
  lie_h_e_nsmul := by rw [smul_lie, raise_grade B ι b matrix, two_smul, two_smul]
  lie_h_f_nsmul := by rw [smul_lie, lower_grade B ι b matrix, smul_neg, two_smul, two_smul]

include matrix in
theorem first_part_nonzero [NeZero r] : part B ι b 1 ≠ ⊥ := by
  have h : raising B ι b ∈ part B ι b 1 := by
    rw [part_iff, Nat.cast_one, one_smul]
    exact ⟨raise_grade B ι b matrix, lie_self _⟩
  exact fun e => (principal_sl2 B ι b matrix).e_ne_zero (by rwa [e, Submodule.mem_bot] at h)

end Liu1912.Cartan.Based.Principal
