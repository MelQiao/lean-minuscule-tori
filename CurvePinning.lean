module

public import CurveLieGrade
public import CurveMinPinned
public import CurveMinIntegral

/-! The Cartan comes from the pinning. On the adjoint side
the coweight ϱ is the integral functional taking every simple
root to 1. Both f₋ and the raising element are calculated. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Principal
open Module LieAlgebra

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsRootSystem] (B : P.Base) {r : ℕ} (ι : Fin r ≃ B.support)
    {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
    (b : LieAlgebra.Basis (Fin r) H)

def principal : Xmin.Lattice P := B.toWeightBasisInt.constr ℤ (fun _ => (1 : ℤ))

omit [P.IsRootSystem] in
theorem principal_simple (i : B.support) :
    principal B (P.rootSpanMem ℤ i.val) = 1 := by
  have e : B.toWeightBasisInt i = P.rootSpanMem ℤ i.val :=
    Subtype.ext (B.coe_toWeightBasisInt_apply i)
  rw [← e, principal, Module.Basis.constr_basis]

def grading : N := Xmin.realize B (principal B)

theorem simple_grade (i : B.support) : P.root' i.val (grading B) = 1 := by
  rw [grading, Xmin.realize_simple, principal_simple, Int.cast_one]

def simpleCoroots : Module.Basis (Fin r) ℂ N := B.toCoweightBasis.reindex ι.symm

theorem simpleCoroots_apply (i : Fin r) : simpleCoroots B ι i = P.coroot (ι i).val := by
  rw [simpleCoroots, Module.Basis.reindex_apply, B.toCoweightBasis_apply]
  rfl

def cartan : N →ₗ[ℂ] L := (simpleCoroots B ι).constr ℂ b.h

theorem cartan_simple (i : Fin r) :
    cartan B ι b (P.coroot (ι i).val) = b.h i := by
  rw [← simpleCoroots_apply, cartan, Module.Basis.constr_basis]

theorem cartan_injective : Function.Injective (cartan B ι b) := by
  intro x y h
  rw [cartan, Module.Basis.constr_apply_fintype, Module.Basis.constr_apply_fintype] at h
  exact (simpleCoroots B ι).equivFun.injective (funext (Fintype.linearIndependent_iffₛ.mp b.linInd _ _ h))

theorem cartan_range : (cartan B ι b).range = H.toSubmodule := by
  rw [b.coe_cartan_eq_span]
  apply le_antisymm
  · rintro v ⟨x, rfl⟩
    rw [cartan, Module.Basis.constr_apply_fintype]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    exact ⟨_, cartan_simple B ι b i⟩

def lowering : L := ∑ i, b.f i

def raiseMap : N →ₗ[ℂ] L := (simpleCoroots B ι).constr ℂ b.e

def raising : L := raiseMap B ι b ((2 : ℂ) • grading B)

theorem lower_one (i : Fin r) : ⁅b.e i, lowering b⁆ = b.h i := by
  rw [lowering, lie_sum, Finset.sum_eq_single i, (b.sl2 i).lie_e_f]
  · exact fun j _ h => b.lie_e_f_ne i j h.symm
  · simp

theorem lower_map (v : N) : ⁅raiseMap B ι b v, lowering b⁆ = cartan B ι b v := by
  rw [raiseMap, cartan, Module.Basis.constr_apply_fintype, Module.Basis.constr_apply_fintype, sum_lie]
  simp only [smul_lie, lower_one]

theorem principal_bracket :
    ⁅raising B ι b, lowering b⁆ = (2 : ℂ) • cartan B ι b (grading B) := by
  rw [raising, lower_map, map_smul]

theorem raise_range : (raiseMap B ι b).range = Submodule.span ℂ (Set.range b.e) := by
  apply le_antisymm
  · rintro v ⟨x, rfl⟩
    rw [raiseMap, Module.Basis.constr_apply_fintype]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    exact ⟨simpleCoroots B ι i, Module.Basis.constr_basis _ _ _ _⟩

theorem raising_unique : ∃! e : L, e ∈ Submodule.span ℂ (Set.range b.e) ∧
    ⁅e, lowering b⁆ = (2 : ℂ) • cartan B ι b (grading B) := by
  rw [← raise_range B ι]
  refine ⟨raising B ι b, ⟨⟨_, rfl⟩, principal_bracket B ι b⟩, ?_⟩
  rintro e ⟨⟨v, rfl⟩, h⟩
  rw [lower_map, ← map_smul] at h
  exact congrArg (raiseMap B ι b) (cartan_injective B ι b h)

end Liu1912.Cartan.Based.Principal
