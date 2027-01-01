module

public import CurvePrincipalDiagram
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.DFinsupp

/-! Definition 14.1(1). Index by the positive integers for which
the *whole* simultaneous subspace is nonzero. The index set is
finite by the spectrum bound. No exponent table is required. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Principal
open Module LieAlgebra

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsRootSystem] (B : P.Base) {r : ℕ} (ι : Fin r ≃ B.support)
    {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
    (b : LieAlgebra.Basis (Fin r) H)

def part (j : ℕ) : Submodule ℂ L :=
  (ad ℂ L (cartan B ι b (grading B))).eigenspace (j : ℂ) ⊓
    (ad ℂ L (raising B ι b)).ker

theorem part_iff (j : ℕ) (v : L) : v ∈ part B ι b j ↔
    ⁅cartan B ι b (grading B), v⁆ = (j : ℂ) • v ∧ ⁅raising B ι b, v⁆ = 0 := by
  rw [part, Submodule.mem_inf, Module.End.mem_eigenspace_iff, LinearMap.mem_ker]
  rfl

def Exponent := {j : ℕ // 0 < j ∧ part B ι b j ≠ ⊥}

def degree (j : Exponent B ι b) : ℕ := j.val

theorem degree_injective : Function.Injective (degree B ι b) :=
  fun _ _ e => Subtype.ext e

theorem positive (j : Exponent B ι b) : 0 < degree B ι b j := j.property.1

def pieces (j : Exponent B ι b) : Submodule ℂ L := part B ι b (degree B ι b j)

theorem nonzero (j : Exponent B ι b) : pieces B ι b j ≠ ⊥ := j.property.2

theorem eigen (j : Exponent B ι b) :
    (ad ℂ L (cartan B ι b (grading B))).HasEigenvalue (degree B ι b j : ℂ) := by
  rw [Module.End.hasEigenvalue_iff]
  intro e
  apply nonzero B ι b j
  exact le_antisymm (inf_le_left.trans e.le) bot_le

instance exponents [Module.Finite ℂ L] : Fintype (Exponent B ι b) := by
  let f : Exponent B ι b → (ad ℂ L (cartan B ι b (grading B))).Eigenvalues :=
    fun j => ⟨_, eigen B ι b j⟩
  exact Fintype.ofInjective f fun j k e => degree_injective B ι b
    (Nat.cast_injective (R := ℂ) (congrArg Subtype.val e))

theorem direct : iSupIndep (pieces B ι b) := by
  let f : Exponent B ι b → ℂ := fun j => (degree B ι b j : ℂ)
  have hf : Function.Injective f :=
    (Nat.cast_injective (R := ℂ)).comp (degree_injective B ι b)
  exact ((ad ℂ L (cartan B ι b (grading B))).eigenspaces_iSupIndep.comp hf).mono
    (fun _ => inf_le_left)

open scoped Classical in
theorem sum_injective :
    Function.Injective (DFinsupp.lsum ℕ fun j => (pieces B ι b j).subtype) := by
  classical
  exact (direct B ι b).dfinsupp_lsum_injective

end Liu1912.Cartan.Based.Principal
