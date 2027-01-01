module

public import CurveGeneric
public import CurveIndex

/-! A single simply transitive unramified closed fibre suffices to
establish the Galois condition. It need not be the fibre under study. -/

@[expose] public section
noncomputable section
namespace Liu1912.Curve
open scoped Pointwise

variable (G : Type) [Group G] {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [MulSemiringAction G B] [SMulCommClass G A B] (p : Ideal A) (c : p.primesOver B)

theorem faithful_of_free_orbit (free : Function.Injective (fun g : G => g • c)) :
    FaithfulSMul G B := by
  constructor
  intro g h e
  apply inv_injective
  apply free
  apply Subtype.ext
  ext a
  change a ∈ g⁻¹ • c.val ↔ a ∈ h⁻¹ • c.val
  rw [Ideal.mem_inv_pointwise_smul_iff, Ideal.mem_inv_pointwise_smul_iff, e]

variable [Finite G] [IsDedekindDomain A] [Module.Finite A B] [Module.IsTorsionFree A B]
  [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B] [Algebra.FiniteType ℂ B] [p.IsMaximal]
  (orbit : Function.Bijective (fun g : G => g • c)) (et : Algebra.IsUnramifiedAt A c.val)

include orbit et in
theorem degree_of_torsor_fibre : Nat.card G = Module.finrank A B := by
  let _ := Fintype.ofFinite G
  let e := Equiv.ofBijective _ orbit
  let _ := Fintype.ofEquiv G e
  have mult (d : p.primesOver B) : d.val.ramificationIdx A * d.val.inertiaDeg A = 1 := by
    rw [inertiaDeg_eq_one p d, mul_one]
    obtain ⟨g, rfl⟩ := orbit.surjective d
    rw [Ideal.coe_smul_primesOver, Ideal.ramificationIdx_smul, Ideal.ramificationIdx_eq_one]
  rw [← Ideal.sum_ramification_inertia_eq_finrank p B, Nat.card_congr e, Nat.card_eq_fintype_card]
  simp only [mult, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

include orbit et in
theorem galois_of_torsor_fibre [IsDomain B] : IsGaloisGroup G A B := by
  have := faithful_of_free_orbit G p c orbit.injective
  exact galois_of_degree G A B (degree_of_torsor_fibre G p c orbit et)

end Liu1912.Curve
