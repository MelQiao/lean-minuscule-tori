module

public import CurvePrincipalAction
public import Mathlib.Algebra.Lie.Basis.Base
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Identify the numbered root pairing with the root pairing of the
Cartan in a Killing Lie algebra, including its action on root spaces. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Principal
open Module LieAlgebra LieAlgebra.IsKilling

variable {r : ℕ} {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
    (b : LieAlgebra.Basis (Fin r) H)
    [Module.Finite ℂ L] [IsKilling ℂ L]

theorem canonical_matrix (i j : Fin r) :
    letI := b.isCartanSubalgebra
    (rootSystem H).pairingIn ℤ (b.baseSupportEquiv i).val (b.baseSupportEquiv j).val = b.A i j := by
  let := b.isCartanSubalgebra
  change b.base.cartanMatrix (b.baseSupportEquiv i) (b.baseSupportEquiv j) = _
  rw [b.cartanMatrix_base_eq, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem canonical_cartan : cartan b.base b.baseSupportEquiv b = H.toSubmodule.subtype := by
  let := b.isCartanSubalgebra
  apply (simpleCoroots b.base b.baseSupportEquiv).ext
  intro i
  rw [simpleCoroots_apply, cartan_simple, rootSystem_coroot_apply, b.coroot_eq_h']
  rfl

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [Finite R] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (B : P.Base) (ι : Fin r ≃ B.support)
    (m : ∀ i j, P.pairingIn ℤ (ι i).val (ι j).val = b.A i j)

include m in
def identify : letI := b.isCartanSubalgebra; P.Equiv (rootSystem H) := by
  letI := b.isCartanSubalgebra
  apply B.equivOfCartanMatrixEq b.base (ι.symm.trans b.baseSupportEquiv)
  intro i j
  obtain ⟨k,rfl⟩ := ι.surjective i
  obtain ⟨l,rfl⟩ := ι.surjective j
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact (canonical_matrix b k l).trans (m k l).symm

theorem identify_simple (i : Fin r) :
    (identify b B ι m).indexEquiv (ι i).val = (b.baseSupportEquiv i).val := by
  let := b.isCartanSubalgebra
  apply (rootSystem H).root.injective
  rw [← RootPairing.Hom.root_weightMap_apply]
  change B.toWeightBasis.equiv b.base.toWeightBasis (ι.symm.trans b.baseSupportEquiv)
    (P.root (ι i).val) = _
  rw [← B.toWeightBasis_apply, Module.Basis.equiv_apply, b.base.toWeightBasis_apply,
    Equiv.trans_apply, Equiv.symm_apply_apply]

theorem identify_cartan : cartan B ι b =
    H.toSubmodule.subtype.comp (identify b B ι m).coweightEquiv.symm.toLinearMap := by
  let := b.isCartanSubalgebra
  apply (simpleCoroots B ι).ext
  intro i
  rw [simpleCoroots_apply, cartan_simple, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hc : (identify b B ι m).coweightEquiv.symm (P.coroot (ι i).val) =
      (rootSystem H).coroot (b.baseSupportEquiv i).val := by
    apply (identify b B ι m).coweightEquiv.symm_apply_eq.mpr
    rw [← identify_simple b B ι m i, RootPairing.Equiv.coweightEquiv_apply,
      RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]
  rw [hc, rootSystem_coroot_apply, b.coroot_eq_h']
  rfl

theorem identify_root (a : R) (x : L)
    (hx : letI := b.isCartanSubalgebra; x ∈ rootSpace H ((identify b B ι m).indexEquiv a).val) (v : N) :
    ⁅cartan B ι b v, x⁆ = P.root' a v • x := by
  let := b.isCartanSubalgebra
  rw [identify_cartan b B ι m, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ← (identify b B ι m).root'_coweightEquiv a v]
  exact LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hx _

end Liu1912.Cartan.Based.Principal
