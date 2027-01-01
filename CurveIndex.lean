module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois

/-! Liu v3, Construction 19.3(1) and Lemma 19.4(2), pp. 371–372.
Compute the ramification of the full cover over the base at a closed point.
This is distinct from the ramification of each projection to the intermediate
curve in Step 2 on p. 384. No choice of formal parameters is involved. -/

@[expose] public section
noncomputable section
namespace Liu1912.Curve
open scoped Pointwise

variable (G : Type) [Group G] [Finite G]
  {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B] [Algebra.FiniteType ℂ B]
  [Module.Finite A B] (p : Ideal A) [p.IsMaximal] (c : p.primesOver B)

/-- A closed point upstairs has residue field ℂ, hence residue degree one. -/
theorem inertiaDeg_eq_one : c.val.inertiaDeg A = 1 := by
  have : c.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal c.val p
  let _ := Ideal.Quotient.field p
  let _ := Ideal.Quotient.field c.val
  have := finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ c.val)
  rw [Ideal.inertiaDeg_eq_of_isMaximal p c.val]
  refine Module.finrank_of_bijective_algebraMap ⟨RingHom.injective _, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ)).surjective x
  exact ⟨algebraMap ℂ (A ⧸ p) z, (IsScalarTower.algebraMap_apply ℂ (A ⧸ p) (B ⧸ c.val) z).symm⟩

variable [MulSemiringAction G B] [SMulCommClass G A B] [IsGaloisGroup G A B]
  [IsDedekindDomain A] [IsDomain B] [Module.IsTorsionFree A B]

/-- Compare the fundamental identity for a finite flat extension with
orbit-stabilizer for the transitive action on the fibre. -/
theorem ramificationIdx_eq_card_stabilizer :
    c.val.ramificationIdx A = Nat.card (MulAction.stabilizer G c) := by
  have deg := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p B G
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p c.val G,
    Ideal.inertiaDegIn_eq_inertiaDeg p c.val G, inertiaDeg_eq_one p c, mul_one] at deg
  have count := (MulAction.stabilizer G c).index_mul_card
  rw [MulAction.index_stabilizer_of_transitive, Nat.card_coe_set_eq] at count
  refine Nat.eq_of_mul_eq_mul_left ?_ (deg.trans count.symm)
  exact Nat.pos_of_ne_zero fun h => (Nat.card_pos (α := G)).ne' (by rw [← count, h, zero_mul])

theorem ramificationIdx_eq_two (s : G) (h : ∀ g : G, g • c = c ↔ g = 1 ∨ g = s)
    (hs : s ≠ 1) : c.val.ramificationIdx A = 2 := by
  rw [ramificationIdx_eq_card_stabilizer G p c, Nat.card_eq_two_iff' 1]
  refine ⟨⟨s, (h s).mpr (.inr rfl)⟩, fun e => hs (congrArg Subtype.val e), ?_⟩
  intro g hg
  exact Subtype.ext (((h g.val).mp g.property).resolve_left fun e => hg (Subtype.ext e))

theorem ramificationIdx_eq_one (h : ∀ g : G, g • c = c → g = 1) :
    c.val.ramificationIdx A = 1 := by
  rw [ramificationIdx_eq_card_stabilizer G p c, Nat.card_eq_one_iff_exists]
  exact ⟨1, fun g => Subtype.ext (h g.val g.property)⟩

end Liu1912.Curve
