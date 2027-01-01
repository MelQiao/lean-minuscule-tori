module

public import CurveSchemeMap
public import CurveQuotient

/-! The affine quotient of the labelled cover. The points over p below
are the support of the fibre, without its possible scheme multiplicities. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveSpec
open AlgebraicGeometry CategoryTheory MulAction Fibre.Affine
open scoped Pointwise

abbrev space (R : Type) [CommRing R] := Spec (.of R)

def point {R : Type} [CommRing R] (p : Ideal R) [p.IsPrime] : space R :=
  (⟨p, inferInstance⟩ : PrimeSpectrum R)

def base (A B : Type) [CommRing A] [CommRing B] [Algebra A B] : space B ⟶ space A :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (p : Ideal A) [p.IsPrime]

abbrev Support (A' : Type) [CommRing A'] [Algebra A A'] :=
  {x : space A' // base A A' x = point p}

theorem base_point (c : p.primesOver B) : base A B (point c.val) = point p :=
  PrimeSpectrum.ext (Ideal.over_def c.val p).symm

def supportEquiv (A' : Type) [CommRing A'] [Algebra A A'] :
    p.primesOver A' ≃ Support p A' where
  toFun c := ⟨point c.val, base_point p c⟩
  invFun x := by
    let P : PrimeSpectrum A' := x.val
    exact ⟨P.asIdeal, P.isPrime, ⟨(congrArg PrimeSpectrum.asIdeal x.property).symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem supportEquiv_apply (c : p.primesOver B) :
    (supportEquiv p B c).val = point c.val := rfl

theorem base_finite [Module.Finite A B] : AlgebraicGeometry.IsFinite (base A B) :=
  (AlgebraicGeometry.IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

theorem base_surjective [Algebra.IsIntegral A B] [FaithfulSMul A B] :
    AlgebraicGeometry.Surjective (base A B) :=
  ⟨Algebra.IsIntegral.comap_surjective A B⟩

variable (G : Type) [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
  {I : Type} [MulAction G I]

local notation "D" => (invariant G A B I)

/-- The morphism from the copy with label j to the quotient. -/
def sheet (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    [MulSemiringAction G B] [SMulCommClass G A B] (j : I) :
    space B ⟶ space (invariant G A B I) :=
  Spec.map (CommRingCat.ofHom (projection G j).toRingHom)

theorem sheet_over (j : I) : sheet G A B j ≫ base A D = base A B := by
  unfold sheet base
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (projection G (A := A) (B := B) j).comp_algebraMap)

omit [p.IsPrime] in
theorem sheet_point (c : p.primesOver B) (j : I) :
    sheet G A B j (point c.val) = point (image G p (c, j)).val := rfl

omit [p.IsPrime] in
theorem sheet_closed [Module.Finite A B] [p.IsMaximal] [Finite I]
    (c : p.primesOver B) (j : I) :
    IsClosed {sheet G A B j (point c.val)} := by
  rw [sheet_point]
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
    (Fibre.Affine.isMaximal G p (image G p (c, j)))

theorem sheet_finite [Module.Finite A B] (j : I) :
    AlgebraicGeometry.IsFinite (sheet G A B j) := by
  have : AlgebraicGeometry.IsFinite (sheet G A B j ≫ base A D) := by
    rw [sheet_over]
    exact base_finite
  exact AlgebraicGeometry.IsFinite.of_comp _ (base A D)

theorem sheet_surjective [Module.Finite A B] [IsPretransitive G I] (j : I) :
    AlgebraicGeometry.Surjective (sheet G A B j) := by
  have hf : (projection G j : D →ₐ[A] B).toRingHom.Finite :=
    (AlgebraicGeometry.IsFinite.SpecMap_iff _).mp (sheet_finite G (A := A) (B := B) j)
  exact ⟨hf.to_isIntegral.comap_surjective (injective_projection G A B I j)⟩

theorem quotient_finite [Module.Finite A B] [IsNoetherianRing A] [Finite I] :
    AlgebraicGeometry.IsFinite (base A D) := by
  have : Module.Finite A D := Module.Finite.of_injective (invariant G A B I).val.toLinearMap
    Subtype.val_injective
  exact base_finite

theorem quotient_surjective [Algebra.IsIntegral A B] [FaithfulSMul A B] [Nonempty I] :
    AlgebraicGeometry.Surjective (base A D) := by
  obtain ⟨j⟩ := ‹Nonempty I›
  have : AlgebraicGeometry.Surjective (sheet G A B j ≫ base A D) := by
    rw [sheet_over]
    exact base_surjective
  exact AlgebraicGeometry.Surjective.of_comp (sheet G A B j) _

variable [Finite G] [Finite I]

def orbitSupport : Fibre.Point G (p.primesOver B) I ≃ Support p D :=
  (pointEquiv G p).trans (supportEquiv p D)

theorem orbitSupport_apply (c : p.primesOver B) (j : I) :
    (orbitSupport p G (Fibre.label G c j)).val = sheet G A B j (point c.val) := rfl

theorem sheet_eq (c d : p.primesOver B) (i j : I) :
    sheet G A B i (point c.val) = sheet G A B j (point d.val) ↔
      ∃ g : G, g • d = c ∧ g • j = i := by
  rw [← orbitSupport_apply p G c i, ← orbitSupport_apply p G d j,
    ← Subtype.ext_iff, Equiv.apply_eq_iff_eq]
  simp only [Fibre.label, Quotient.eq, orbitRel_apply, mem_orbit_iff, Prod.smul_mk, Prod.mk.injEq]

variable [IsGaloisGroup G A B]

def labelSupport (c : p.primesOver B) :
    orbitRel.Quotient (stabilizer G c) I ≃ Support p D :=
  (Fibre.Affine.fibreEquiv G p c).trans (supportEquiv p D)

theorem labelSupport_apply (c : p.primesOver B) (j : I) :
    (labelSupport p G c (Quotient.mk (orbitRel (stabilizer G c) I) j)).val =
      sheet G A B j (point c.val) := rfl

end Liu1912.CurveSpec
