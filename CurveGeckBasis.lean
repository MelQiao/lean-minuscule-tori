module

public import CurvePrincipalMultiplicity
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basis

/-! Compare both labelled matrices with Mathlib. Given an irreducible
numbered root pairing, Geck's construction produces a compatible Lie
basis. The reverse tests start from a Killing Lie basis. -/

@[expose] public section
noncomputable section
open Module LieAlgebra
namespace Liu1912.Cartan.Based.Principal.MatrixChecks

theorem standard_D4 : ∀ i j, D4.table.entry i j = CartanMatrix.D 4 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem standard_E6 : ∀ i j, E6.table.entry i j = CartanMatrix.E 6 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

variable {r : ℕ} {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

def reindex {I : Type} [Fintype I] (b : LieAlgebra.Basis I H) (e : Fin r ≃ I) :
    LieAlgebra.Basis (Fin r) H where
  A := b.A.reindex e.symm e.symm
  h := b.h ∘ e
  e := b.e ∘ e
  f := b.f ∘ e
  cartan_eq_lieSpan := by
    rw [e.surjective.range_comp]
    exact b.cartan_eq_lieSpan
  span_ef := by rw [e.surjective.range_comp, e.surjective.range_comp, b.span_ef]
  linInd := b.linInd.comp _ e.injective
  nondegen := by
    classical
    apply Matrix.nondegenerate_of_det_ne_zero
    rw [Matrix.det_reindex_self]
    exact b.nondegen.det_ne_zero
  sl2 i := b.sl2 (e i)
  lie_h_h i j := b.lie_h_h (e i) (e j)
  lie_h_e i j := b.lie_h_e (e i) (e j)
  lie_h_f i j := b.lie_h_f (e i) (e j)
  lie_e_f_ne i j h := b.lie_e_f_ne _ _ (e.injective.ne h)

section
open RootPairing.GeckConstruction
variable {R M N : Type} [Fintype R] [DecidableEq R] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (B : P.Base) (ι : Fin r ≃ B.support)

def numBasis := reindex (basis B) ι

theorem compatible (i j : Fin r) :
    P.pairingIn ℤ (ι i).val (ι j).val = (numBasis B ι).A i j := rfl

theorem realize_D4 {ι : Fin 4 ≃ B.support} (h : Xmin.Numbered B ι D4.table) :
    finrank ℂ (part B ι (numBasis B ι) 3) = 2 := by
  rw [multiplicity_D4 (numBasis B ι) (compatible B ι) h 3 (by decide)]
  decide

theorem realize_E6 {ι : Fin 6 ≃ B.support} (h : Xmin.Numbered B ι E6.table) :
    finrank ℂ (part B ι (numBasis B ι) 11) = 1 := by
  rw [multiplicity_E6 (numBasis B ι) (compatible B ι) h 11 (by decide)]
  decide
end

variable [Module.Finite ℂ L] [IsKilling ℂ L]

theorem canonical_D4 (b : LieAlgebra.Basis (Fin 4) H) (h : b.A = CartanMatrix.D 4) :
    finrank ℂ (part b.base b.baseSupportEquiv b 3) = 2 := by
  have c : Xmin.Numbered b.base b.baseSupportEquiv D4.table := by
    intro i j
    rw [canonical_matrix, h, standard_D4]
  rw [multiplicity_D4 b (canonical_matrix b) c 3 (by decide)]
  decide

theorem canonical_E6 (b : LieAlgebra.Basis (Fin 6) H) (h : b.A = CartanMatrix.E 6) :
    finrank ℂ (part b.base b.baseSupportEquiv b 11) = 1 := by
  have c : Xmin.Numbered b.base b.baseSupportEquiv E6.table := by
    intro i j
    rw [canonical_matrix, h, standard_E6]
  rw [multiplicity_E6 b (canonical_matrix b) c 11 (by decide)]
  decide

end Liu1912.Cartan.Based.Principal.MatrixChecks

