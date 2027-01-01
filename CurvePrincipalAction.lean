module

public import CurvePinning

/-! The simple-root normalization of ϱ gives the correct weights
for the two sets of generators. This determines the grading action
on every Lie vector, including repeated exponents. -/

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
theorem simple_brackets (i : Fin r) (v : N) :
    ⁅cartan B ι b v, b.e i⁆ = P.root' (ι i).val v • b.e i ∧
    ⁅cartan B ι b v, b.f i⁆ = -(P.root' (ι i).val v • b.f i) := by
  have hv : v ∈ Submodule.span ℂ (Set.range (simpleCoroots B ι)) := by
    rw [Module.Basis.span_eq]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j, rfl⟩ := hv
    rw [simpleCoroots_apply, cartan_simple, b.lie_h_e, b.lie_h_f, RootPairing.root'_coroot_eq_pairing,
      ← P.algebraMap_pairingIn ℤ, matrix]
    simp [Int.cast_smul_eq_zsmul]
  | zero => simp
  | add v w _ _ a c =>
    simp only [map_add, add_lie, a.1, c.1, a.2, c.2, add_smul, neg_add, and_self]
  | smul s v _ a =>
    simp only [map_smul, smul_lie, a.1, a.2, smul_neg, smul_eq_mul, mul_smul, and_self]

include matrix in
theorem grade_scaling (z : ℂˣ) (g : L ≃ₗ[ℂ] L) (hg : ∀ x y, g ⁅x, y⁆ = ⁅g x, g y⁆)
    (he : ∀ i, g (b.e i) = z.val • b.e i)
    (hf : ∀ i, g (b.f i) = (z⁻¹ : ℂˣ).val • b.f i)
    {j : ℕ} {v : L} (hv : ⁅cartan B ι b (grading B), v⁆ = (j : ℂ) • v) :
    g v = z.val ^ j • v := by
  have pp (i) := (simple_brackets B ι b matrix i (grading B)).1
  have pm (i) := (simple_brackets B ι b matrix i (grading B)).2
  simp only [simple_grade, one_smul] at pp pm
  rw [← zpow_natCast]
  exact generated_action hg b pp pm he hf (by simpa only [Int.cast_natCast] using hv)

end Liu1912.Cartan.Based.Principal
