module

public import CurveQuotient

/-! Liu v3, Lemma 19.4(3) and Proposition 19.13, Step 2, pp. 372, 384.
The two morphisms through the intermediate curve have complementary
ramification indices. We compute both on the affine rings before completion. -/

@[expose] public section
noncomputable section
namespace Liu1912.Fibre.Affine
open MulAction
open scoped Pointwise

variable (G : Type) [Group G] [Finite G] {A B I : Type} [CommRing A] [CommRing B]
  [IsDedekindDomain A] [IsDedekindDomain B] [Algebra A B]
  [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B] [Algebra.FiniteType ℂ B]
  [Module.Finite A B] [MulSemiringAction G B] [SMulCommClass G A B]
  [IsGaloisGroup G A B] [MulAction G I] [IsPretransitive G I]
  (p : Ideal A) [p.IsMaximal] (c : p.primesOver B) (j : I)

local notation "D" => (invariant G A B I)
local notation "π" => (projection G (A := A) (B := B) j)
local notation "q" => (Subtype.val (image G p (c, j)))

/-- The stabilizer of the pair computes the index for the actual projection
at j. Its product with the index below is the index of the full cover. -/
theorem projection_indices :
    let _ := (π).toRingHom.toAlgebra
    c.val.ramificationIdx D = Nat.card (stabilizer G (c, j)) ∧
    c.val.ramificationIdx A = (q).ramificationIdx A * c.val.ramificationIdx D := by
  let _ := (π).toRingHom.toAlgebra
  have : Nonempty I := ⟨j⟩
  have := quotient_finite G A B I
  have := quotient_dedekind G A B I
  have : IsScalarTower A D B := .of_algebraMap_eq fun a => ((π).commutes a).symm
  have : IsScalarTower ℂ D B := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite D B := Module.Finite.of_restrictScalars_finite A D B
  have : FaithfulSMul D B := (faithfulSMul_iff_algebraMap_injective D B).mpr
    (injective_projection G A B I j)
  have : (q).IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal _ p
  have : c.val.LiesOver q := ⟨rfl⟩
  have := projection_commutes G A B I j
  have := projection_galois G A B I j
  let d : (q).primesOver B := Ideal.primesOver.mk q c.val
  refine ⟨(Curve.ramificationIdx_eq_card_stabilizer (stabilizer G j) q d).trans ?_,
    Ideal.ramificationIdx_tower q c.val⟩
  apply Nat.card_congr
  let forward (g : stabilizer (stabilizer G j) d) : stabilizer G (c, j) := by
    have hg : g.val • d = d := g.property
    have he := congrArg Subtype.val hg
    exact ⟨g.val.val, Prod.ext (Subtype.ext he) g.val.property⟩
  let back (g : stabilizer G (c, j)) : stabilizer (stabilizer G j) d := by
    have hg := mem_stabilizer_iff.mp g.property
    have he := congrArg Subtype.val (congrArg Prod.fst hg)
    exact ⟨⟨g.val, congrArg Prod.snd hg⟩, Subtype.ext he⟩
  exact ⟨forward, back, fun _ => rfl, fun _ => rfl⟩

variable [Module.IsTorsionFree A B]

open scoped Classical in
/-- The point on the intermediate curve ramifies over the base exactly
when the reflection moves its label. The projection ramifies in the other case. -/
theorem ramified_indices (s : G) (h : ∀ g : G, g • c = c ↔ g = 1 ∨ g = s) (hs : s ≠ 1) :
    let _ := (π).toRingHom.toAlgebra
    c.val.ramificationIdx D = (if s • j = j then 2 else 1) ∧
    (q).ramificationIdx A = (if s • j = j then 1 else 2) := by
  let _ := (π).toRingHom.toAlgebra
  obtain ⟨e, tower⟩ := projection_indices G p c j
  rw [Curve.ramificationIdx_eq_two G p c s h hs, e] at tower
  dsimp only
  rw [e]
  by_cases hj : s • j = j
  · have count : Nat.card (stabilizer G (c, j)) = 2 := by
      rw [Nat.card_eq_two_iff' 1]
      refine ⟨⟨s, Prod.ext ((h s).mpr (.inr rfl)) hj⟩, fun e => hs (congrArg Subtype.val e), ?_⟩
      intro g hg
      exact Subtype.ext (((h g.val).mp (congrArg Prod.fst (mem_stabilizer_iff.mp g.property))).resolve_left
        fun e => hg (Subtype.ext e))
    rw [ite_eq_left hj, ite_eq_left hj, count]
    rw [count] at tower
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (by rw [one_mul, ← tower])⟩
  · have count : Nat.card (stabilizer G (c, j)) = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨1, fun g => Subtype.ext ?_⟩
      have hg := mem_stabilizer_iff.mp g.property
      exact ((h g.val).mp (congrArg Prod.fst hg)).resolve_right fun e =>
        hj (e ▸ (show g.val • j = j from congrArg Prod.snd hg))
    rw [ite_eq_right hj, ite_eq_right hj, count]
    rw [count, mul_one] at tower
    exact ⟨rfl, tower.symm⟩

theorem unramified_indices (h : ∀ g : G, g • c = c → g = 1) :
    let _ := (π).toRingHom.toAlgebra
    c.val.ramificationIdx D = 1 ∧ (q).ramificationIdx A = 1 := by
  let _ := (π).toRingHom.toAlgebra
  obtain ⟨e, tower⟩ := projection_indices G p c j
  have count : Nat.card (stabilizer G (c, j)) = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨1, fun g => Subtype.ext (h g.val (congrArg Prod.fst (mem_stabilizer_iff.mp g.property)))⟩
  rw [Curve.ramificationIdx_eq_one G p c h, e, count, mul_one] at tower
  exact ⟨e.trans count, tower.symm⟩

end Liu1912.Fibre.Affine
