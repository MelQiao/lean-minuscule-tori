module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-! Liu v3, Construction 19.3(1), p. 371.
A faithful action over the base with order equal to the generic degree
determines the invariant ring on a normal affine base, including at the
branch points. -/

@[expose] public section
noncomputable section
namespace Liu1912.Curve

variable (G : Type) [Group G] [Finite G]

/-- Artin's fixed field theorem forces the fixed field to equal the base. -/
theorem galois_field_of_degree (K L : Type) [Field K] [Field L] [Algebra K L]
    [MulSemiringAction G L] [SMulCommClass G K L] [FaithfulSMul G L]
    (deg : Nat.card G = Module.finrank K L) : IsGaloisGroup G K L := by
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (deg ▸ Nat.card_pos)
  have fixed : (⊥ : IntermediateField K L) = FixedPoints.intermediateField G := by
    let _ := Fintype.ofFinite G
    apply IntermediateField.eq_of_le_of_finrank_eq' bot_le
    rw [IntermediateField.finrank_bot', ← deg, Nat.card_eq_fintype_card]
    exact (FixedPoints.finrank_eq_card G L).symm
  refine ⟨inferInstance, inferInstance, ⟨fun x hx => ?_⟩⟩
  have mem : x ∈ (FixedPoints.intermediateField G : IntermediateField K L) := hx
  rwa [← fixed, IntermediateField.mem_bot] at mem

/-- A finite cover of normal affine curves. The rank condition also forces
injectivity of the structure map, since the finite group has positive order. -/
theorem galois_of_degree (A B : Type) [CommRing A] [CommRing B]
    [IsDomain A] [IsIntegrallyClosed A] [IsDomain B] [Algebra A B] [Module.Finite A B]
    [MulSemiringAction G B] [SMulCommClass G A B] [FaithfulSMul G B]
    (deg : Nat.card G = Module.finrank A B) : IsGaloisGroup G A B := by
  have : FaithfulSMul A B := by
    by_contra hn
    exact (Nat.card_pos (α := G)).ne' (deg.trans (Module.finrank_eq_zero_of_not_faithfulSMul hn))
  let _ := FractionRing.liftAlgebra A (FractionRing B)
  let _ := IsFractionRing.mulSemiringAction G B (FractionRing B)
  have := IsFractionRing.faithfulSMul G B (FractionRing B)
  have := IsFractionRing.smulCommClass G A B (FractionRing A) (FractionRing B)
  apply (IsGaloisGroup.iff_isFractionRing G A B (FractionRing A) (FractionRing B)).mpr
  refine ⟨inferInstance, galois_field_of_degree G _ _ ?_⟩
  rw [IsFractionRing.finrank_eq A (FractionRing A) B (FractionRing B)]
  exact deg

end Liu1912.Curve
