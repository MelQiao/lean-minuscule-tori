module

public import FibreQuotient
public import CurveIndex

/-! Liu v3, Construction 19.3(2) and Lemma 19.4(3), pp. 371–372.
For a transitive set of labels, evaluation on any sheet identifies the
diagonal invariants with the invariants of the stabilizer of that label. -/

@[expose] public section
noncomputable section
namespace Liu1912.Fibre.Affine
open MulAction

/-- Descend normality by cancelling a fixed denominator upstairs. -/
theorem fixed_integrallyClosed (H R S : Type) [Group H] [CommRing R] [CommRing S]
    [Algebra R S] [FaithfulSMul R S] [IsDomain S] [IsIntegrallyClosed S]
    [MulSemiringAction H S] [SMulCommClass H R S] [Algebra.IsInvariant R S H] :
    IsIntegrallyClosed R := by
  have := IsDomain.of_faithfulSMul R S
  let i : FractionRing R →ₐ[R] FractionRing S := IsFractionRing.liftAlgHom
    (g := Algebra.ofId R (FractionRing S)) (FaithfulSMul.algebraMap_injective R _)
  refine (isIntegrallyClosed_iff (FractionRing R)).mpr ?_
  intro x hx
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := S) (hx.map i).tower_top
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective R x
  have hb₀ := nonZeroDivisors.ne_zero hb
  have hmul : s * algebraMap R S b = algebraMap R S a := by
    apply IsFractionRing.injective S (FractionRing S)
    rw [map_mul, hs, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← i.commutes, ← i.commutes, ← map_mul]
    exact congrArg i (eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr hb₀) |>.mp
      he.symm)
  have hfix (g : H) : g • s = s := by
    apply mul_right_cancel₀ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R S)).mpr hb₀)
    rw [hmul]
    simpa only [smul_mul', smul_algebraMap] using congrArg (g • ·) hmul
  obtain ⟨r, hr⟩ := Algebra.IsInvariant.isInvariant (A := R) s hfix
  refine ⟨r, i.injective ?_⟩
  change i (algebraMap R (FractionRing R) r) = i x
  rw [i.commutes, IsScalarTower.algebraMap_apply R S, hr, hs]

variable (G A B I : Type) [Group G] [CommRing A] [CommRing B] [Algebra A B]
  [MulSemiringAction G B] [SMulCommClass G A B] [MulAction G I]

local notation "D" => (invariant G A B I)

theorem quotient_torsionFree [Module.IsTorsionFree A B] : Module.IsTorsionFree A D :=
  inferInstance

variable [IsPretransitive G I]

/-- A single projection determines every other component by equivariance. -/
theorem injective_projection (j : I) :
    Function.Injective (projection G j : D →ₐ[A] B) := by
  intro a b h
  apply Subtype.ext
  funext i
  obtain ⟨g, rfl⟩ := exists_smul_eq G j i
  change projection G (g • j) a = projection G (g • j) b
  rw [projection_smul, projection_smul, h]

theorem projection_range (j : I) (x : B) :
    (∃ f : D, projection G j f = x) ↔ ∀ g : stabilizer G j, g • x = x := by
  constructor
  · rintro ⟨f, rfl⟩ g
    rw [Subgroup.smul_def, ← projection_smul, mem_stabilizer_iff.mp g.property]
  intro hx
  choose k hk using exists_smul_eq G j
  let f (i : I) := k i • x
  have eq (g : G) : f (g • j) = g • x := by
    have h : g⁻¹ * k (g • j) ∈ stabilizer G j := by
      rw [mem_stabilizer_iff, mul_smul, hk, inv_smul_smul]
    apply inv_smul_eq_iff.mp
    change g⁻¹ • k (g • j) • x = x
    rw [← mul_smul]
    exact hx ⟨_, h⟩
  have hf : f ∈ D := by
    intro g
    funext i
    obtain ⟨u, rfl⟩ := exists_smul_eq G j i
    change g • f (g⁻¹ • u • j) = f (u • j)
    rw [← mul_smul g⁻¹ u j, eq, eq, mul_smul, smul_inv_smul]
  exact ⟨⟨f, hf⟩, show f j = x by simpa using eq 1⟩

/-- Use the actual projection when making B an algebra over the quotient. -/
theorem projection_commutes (j : I) :
    let _ := (projection G (A := A) (B := B) j).toRingHom.toAlgebra
    SMulCommClass (stabilizer G j) D B := by
  let _ := (projection G (A := A) (B := B) j).toRingHom.toAlgebra
  constructor
  intro g f x
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
  exact congrArg (· * (g • x)) ((projection_range G A B I j _).mp ⟨f, rfl⟩ g)

theorem projection_invariant (j : I) :
    let _ := (projection G (A := A) (B := B) j).toRingHom.toAlgebra
    Algebra.IsInvariant D B (stabilizer G j) := by
  let _ := (projection G (A := A) (B := B) j).toRingHom.toAlgebra
  exact ⟨fun x => (projection_range G A B I j x).mpr⟩

theorem projection_galois [IsGaloisGroup G A B] (j : I) :
    let _ := (projection G (A := A) (B := B) j).toRingHom.toAlgebra
    IsGaloisGroup (stabilizer G j) D B := by
  let _ := (projection G (A := A) (B := B) j).toRingHom.toAlgebra
  have : FaithfulSMul G B := IsGaloisGroup.faithful A
  exact ⟨inferInstance, projection_commutes G A B I j, projection_invariant G A B I j⟩

variable [Nonempty I] [IsNoetherianRing A] [Module.Finite A B]

theorem quotient_finite : Module.Finite A D := by
  obtain ⟨j⟩ := ‹Nonempty I›
  exact Module.Finite.of_injective (projection G j).toLinearMap (injective_projection G A B I j)

theorem quotient_finiteType [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B]
    [Algebra.FiniteType ℂ A] : Algebra.FiniteType ℂ D := by
  have := quotient_finite G A B I
  exact Algebra.FiniteType.trans (S := A) inferInstance inferInstance

theorem quotient_dedekind [Nontrivial A] [Ring.DimensionLEOne A] [IsDomain B]
    [IsIntegrallyClosed B] : IsDedekindDomain D := by
  obtain ⟨j⟩ := ‹Nonempty I›
  let _ := (projection G (A := A) (B := B) j).toRingHom.toAlgebra
  have : FaithfulSMul D B := (faithfulSMul_iff_algebraMap_injective D B).mpr
    (injective_projection G A B I j)
  have := projection_commutes G A B I j
  have := projection_invariant G A B I j
  have := quotient_finite G A B I
  have := IsDomain.of_faithfulSMul D B
  exact { IsNoetherianRing.of_finite A D, Ring.DimensionLEOne.of_isIntegral A D,
    fixed_integrallyClosed (stabilizer G j) D B with }

end Liu1912.Fibre.Affine
