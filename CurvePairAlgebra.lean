module

public import CurveFreeRegular

/-! Ring form of the fibre product in Construction 19.3(1).
From the equation on the full Weyl quotient and the pushout, prove
the invariant-ring property and the finite étale assertion on D ≠ 0. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct


section
variable {D A C B : Type} [CommRing D] [CommRing A] [CommRing C] [CommRing B]
    [Algebra D C] (h : D →+* A) (j : A →+* B) (t : C →+* B)
    (e : ∀ b : D, t (algebraMap D C b) = j (h b))

def PairAlgebra : Prop :=
  letI := h.toAlgebra
  letI := j.toAlgebra
  letI := t.toAlgebra
  letI := (j.comp h).toAlgebra
  letI : IsScalarTower D A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower D C B := IsScalarTower.of_algebraMap_eq (fun b => (e b).symm)
  Algebra.IsPushout D A C B
theorem commutes_of_fixed {A B W : Type} [CommRing A] [CommRing B] [Group W]
    [MulSemiringAction W B] (j : A →+* B) (fixed : ∀ (w : W) a, w • j a = j a) :
    letI := j.toAlgebra
    SMulCommClass W A B := by
  let _ := j.toAlgebra
  refine ⟨fun w a b => ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
  exact congrArg (· * (w • b)) (fixed w a)

variable (prod : PairAlgebra h j t e) {W : Type} [Group W] [Fintype W]
    [MulSemiringAction W C] [MulSemiringAction W B]
    [SMulCommClass W D C] [Algebra.IsInvariant D C W]
    (inj : Injective (algebraMap D C)) (unit : IsUnit (Fintype.card W : D))
    (fixed : ∀ (w : W) a, w • j a = j a)
    (move : ∀ (w : W) b, w • t b = t (w • b))

include prod inj unit fixed move in
theorem PairAlgebra.invariants :
    letI := j.toAlgebra
    Injective j ∧ Algebra.IsInvariant A B W := by
  let _ := h.toAlgebra
  let _ := j.toAlgebra
  let _ := t.toAlgebra
  let _ := (j.comp h).toAlgebra
  have : IsScalarTower D A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower D C B :=
    IsScalarTower.of_algebraMap_eq (fun b => (e b).symm)
  have : Algebra.IsPushout D A C B := prod
  have := commutes_of_fixed j fixed
  exact FreeAction.base_change D A C B W inj unit move
end

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {A B : Type} [CommRing A] [CommRing B] [MulSemiringAction P.weylGroup B]
    (h : weylRing P →+* A) (j : A →+* B) (t : Functions M →+* B)
    (e : ∀ b : weylRing P, t b.val = j (h b)) (prod : PairAlgebra h j t e)
    (fixed : ∀ (w : P.weylGroup) a, w • j a = j a)
    (move : ∀ (w : P.weylGroup) b, w • t b = t (transport w.val b))

include prod fixed move in
set_option maxHeartbeats 800000 in
theorem pair_invariants [Finite P.weylGroup] :
    letI := j.toAlgebra
    Injective j ∧ Algebra.IsInvariant A B P.weylGroup := by
  let _ := Fintype.ofFinite P.weylGroup
  let _ := action P.weylGroup.subtype
  have := action_comm P.weylGroup.subtype
  have : SMulCommClass P.weylGroup (weylRing P) (Functions M) := by
    refine ⟨fun w a b => ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    exact congrArg (· * (w • b)) (a.property w)
  have : Algebra.IsInvariant (weylRing P) (Functions M) P.weylGroup :=
    inferInstanceAs (Algebra.IsInvariant (FixedPoints.subalgebra ℂ (Functions M) P.weylGroup)
      (Functions M) P.weylGroup)
  apply PairAlgebra.invariants h j t e prod (fun _ _ h => Subtype.ext h) _ fixed move
  have hu : IsUnit (Fintype.card P.weylGroup : ℂ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast
    Fintype.card_ne_zero)
  simpa only [map_natCast] using hu.map (algebraMap ℂ (weylRing P))

variable [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    [Fintype R] [P.IsCrystallographic] [P.IsReduced]
    (base : P.Base) {r : ℕ} (ι : Fin r ≃ base.support) (reg : IsUnit (t (allRoots P)))

include prod fixed move base ι reg in
theorem pair_finite_etale :
    letI := j.toAlgebra
    Module.Finite A B ∧ Algebra.Etale A B := by
  let _ := j.toAlgebra
  have := Finite.of_injective _ (perm_faithful base ι)
  have := commutes_of_fixed j fixed
  obtain ⟨hinj, _⟩ := pair_invariants h j t e prod fixed move
  exact FreeAction.finite_etale A hinj (free_regular base ι t move reg)

end Liu1912.Cartan.Based
