module

public import CurvePrincipalComplement
public import CurveRootHeight
public import CurveHeightTable

/-! Actual exponents and multiplicities in the two root systems.
D₄ has a single degree-three summand of rank two. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Principal
open Module LieAlgebra

section
variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsRootSystem] (B : P.Base) {r : ℕ} (ι : Fin r ≃ B.support)
    {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
    (b : LieAlgebra.Basis (Fin r) H)

theorem degree_iff (j : ℕ) (hj : 0 < j) :
    (∃ a : Exponent B ι b, degree B ι b a = j) ↔ part B ι b j ≠ ⊥ := by
  constructor
  · rintro ⟨a, rfl⟩
    exact a.property.2
  · exact fun h => ⟨⟨j, hj, h⟩, rfl⟩

variable [Module.Finite ℂ L]     [P.IsCrystallographic]
    (matrix : ∀ i j, P.pairingIn ℤ (ι i).val (ι j).val = b.A i j)

include matrix in
theorem part_complement (j : ℕ) :
    let V := grade (cartan B ι b (grading B)) j
    let W := (grade (cartan B ι b (grading B)) (j + 1)).map (ad ℂ L (lowering b))
    part B ι b j ⊔ W = V ∧ Disjoint (part B ι b j) W ∧
    finrank ℂ V = finrank ℂ (grade (cartan B ι b (grading B)) (j + 1)) +
      finrank ℂ (part B ι b j) :=
  grade_complement (raise_grade B ι b matrix) (lower_grade B ι b matrix) (principal_bracket B ι b) j

include matrix in
theorem part_count [IsKilling ℂ L] [Finite R] [P.IsReduced] (j : ℕ) (hj : 0 < j) :
    Nat.card {a : R // B.height a = (j : ℤ)} =
      Nat.card {a : R // B.height a = ((j + 1 : ℕ) : ℤ)} + finrank ℂ (part B ι b j) := by
  rw [← finrank_positive_grade B ι b matrix j hj,
    ← finrank_positive_grade B ι b matrix (j + 1) (Nat.succ_pos j)]
  exact (part_complement B ι b matrix j).2.2

end

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsRootSystem] {B : P.Base}
    {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
    [P.IsCrystallographic] [Module.Finite ℂ L] [Finite R] [P.IsReduced] [IsKilling ℂ L]

section
variable {ι : Fin 4 ≃ B.support} (b : LieAlgebra.Basis (Fin 4) H)
    (m : ∀ i j, P.pairingIn ℤ (ι i).val (ι j).val = b.A i j)
    (c : Xmin.Numbered B ι D4.table)

include m c

theorem multiplicity_D4 (j : ℕ) (hj : 0 < j) :
    finrank ℂ (part B ι b j) =
      (if j = 3 then 2 else if j = 1 ∨ j = 5 then 1 else 0) := by
  have h := part_count B ι b m j hj
  exact Nat.add_left_cancel (h.symm.trans (height_drop_D4 c j hj))

theorem support_D4 (j : ℕ) :
    (∃ a : Exponent B ι b, degree B ι b a = j) ↔
      j ∈ ({1, 3, 5} : Finset ℕ) := by
  by_cases hj : 0 < j
  · rw [degree_iff B ι b j hj, ne_eq, ← Submodule.finrank_eq_zero, multiplicity_D4 b m c j hj]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> tauto
  · have eq : j = 0 := by omega
    subst j
    simp only [Finset.mem_insert, Finset.mem_singleton, zero_ne_one, OfNat.zero_ne_ofNat,
      or_self, iff_false]
    rintro ⟨a, ha⟩
    exact (positive B ι b a).ne' ha

end

section
variable {ι : Fin 6 ≃ B.support} (b : LieAlgebra.Basis (Fin 6) H)
    (m : ∀ i j, P.pairingIn ℤ (ι i).val (ι j).val = b.A i j)
    (c : Xmin.Numbered B ι E6.table)

include m c

theorem multiplicity_E6 (j : ℕ) (hj : 0 < j) :
    finrank ℂ (part B ι b j) =
      (if j ∈ ({1, 4, 5, 7, 8, 11} : Finset ℕ) then 1 else 0) := by
  have h := part_count B ι b m j hj
  exact Nat.add_left_cancel (h.symm.trans (height_drop_E6 c j hj))

theorem support_E6 (j : ℕ) :
    (∃ a : Exponent B ι b, degree B ι b a = j) ↔
      j ∈ ({1, 4, 5, 7, 8, 11} : Finset ℕ) := by
  by_cases hj : 0 < j
  · rw [degree_iff B ι b j hj, ne_eq, ← Submodule.finrank_eq_zero, multiplicity_E6 b m c j hj]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> tauto
  · have eq : j = 0 := by omega
    subst j
    simp only [Finset.mem_insert, Finset.mem_singleton, zero_ne_one, OfNat.zero_ne_ofNat,
      or_self, iff_false]
    rintro ⟨a, ha⟩
    exact (positive B ι b a).ne' ha

end

end Liu1912.Cartan.Based.Principal

