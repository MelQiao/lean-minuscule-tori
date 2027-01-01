module

public import CurvePairAlgebra

/-! Finiteness of the algebra of pairs before removing the branch
divisor. This uses the entire ring of Weyl invariants. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct

theorem symmetric_finite_type (M : Type) [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M] :
    Algebra.FiniteType ℂ (Functions M) := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℂ) (M := M)
  classical
  let t := Finset.univ.image (fun i => SymmetricAlgebra.ι ℂ M (s i))
  let A := Algebra.adjoin ℂ (t : Set (Functions M))
  refine ⟨t, eq_top_iff.mpr ?_⟩
  intro x hx
  clear hx
  change x ∈ A
  induction x using SymmetricAlgebra.induction with
  | algebraMap z => exact A.algebraMap_mem z
  | mul _ _ ha hb => exact A.mul_mem ha hb
  | add _ _ ha hb => exact A.add_mem ha hb
  | ι v =>
    have hv : v ∈ Submodule.span ℂ (Set.range s) := by rw [hs]; trivial
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Algebra.subset_adjoin (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    | zero => rw [map_zero]; exact A.zero_mem
    | add x y _ _ h k => rw [map_add]; exact A.add_mem h k
    | smul z x _ h => rw [map_smul]; exact A.smul_mem h z

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N) [Module.Finite ℂ M]

theorem weyl_finite [Finite P.weylGroup] : Module.Finite (weylRing P) (Functions M) := by
  let _ := action P.weylGroup.subtype
  let _ := action_comm P.weylGroup.subtype
  have := symmetric_finite_type M
  have : Algebra.FiniteType (weylRing P) (Functions M) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  have : Algebra.IsIntegral (weylRing P) (Functions M) :=
    Algebra.IsInvariant.isIntegral (FixedPoints.subalgebra ℂ (Functions M) P.weylGroup)
      (Functions M) P.weylGroup
  exact Algebra.IsIntegral.finite

section
variable {D A C B : Type} [CommRing D] [CommRing A] [CommRing C] [CommRing B]
    [Algebra D C] (h : D →+* A) (j : A →+* B) (t : C →+* B)
    (e : ∀ b : D, t (algebraMap D C b) = j (h b))

theorem PairAlgebra.finite [Module.Finite D C] (prod : PairAlgebra h j t e) : j.Finite := by
  let _ := h.toAlgebra
  let _ := j.toAlgebra
  let _ := t.toAlgebra
  let _ := (j.comp h).toAlgebra
  have : IsScalarTower D A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower D C B := IsScalarTower.of_algebraMap_eq (fun b => (e b).symm)
  have : Algebra.IsPushout D A C B := prod
  let i := Algebra.IsPushout.equiv D A C B
  exact Module.Finite.of_surjective i.toLinearMap i.surjective

end

end Liu1912.Cartan.Based
