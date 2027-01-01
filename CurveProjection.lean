module

public import CurveComparison

/-! The projection from a labelled copy of the upper curve has index
the order of the common stabilizer. At a free pair its completed map
is an isomorphism, with no compatibility assumed of local coordinates. -/

@[expose] public section
noncomputable section
namespace Liu1912.Fibre.Affine
open Curve Quadratic MulAction
open scoped Pointwise

variable (G : Type) [Group G] [Finite G] {A B I : Type} [CommRing A] [CommRing B]
  [IsDedekindDomain A] [IsDedekindDomain B] [Algebra A B]
  [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B] [Algebra.FiniteType ℂ A]
  [Module.Finite A B] [Module.IsTorsionFree A B] [MulSemiringAction G B] [SMulCommClass G A B]
  [IsGaloisGroup G A B] [MulAction G I] [IsPretransitive G I]
  (p : Ideal A) [p.IsMaximal] (hp : p ≠ 0) (c : p.primesOver B) (j : I)

local notation "D" => (invariant G A B I)
local notation "π" => (projection G (A := A) (B := B) j)
local notation "Q" => (Subtype.val (image G p (c, j)))

include hp in
theorem completed_projection :
    let P := FormalMap.pull (π).toRingHom (p := Q) (q := c.val) le_rfl
    Function.Injective P ∧
      ((∀ g : G, g • c = c → g • j = j → g = 1) → Function.Surjective P) := by
  let _ := (π).toRingHom.toAlgebra
  have : Nonempty I := ⟨j⟩
  have := quotient_finite G A B I
  have := quotient_dedekind G A B I
  have := quotient_finiteType G A B I
  have : Algebra.FiniteType ℂ B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : IsScalarTower A D B := .of_algebraMap_eq fun a => ((π).commutes a).symm
  have : IsScalarTower ℂ D B := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite D B := Module.Finite.of_restrictScalars_finite A D B
  have : Module.IsTorsionFree D B := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (injective_projection G A B I j)
  have : (Q).IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal _ p
  have : c.val.LiesOver Q := ⟨rfl⟩
  have hq : Q ≠ 0 := Ideal.ne_bot_of_liesOver_of_ne_bot hp Q
  let t : (Q).primesOver B := Ideal.primesOver.mk Q c.val
  obtain ⟨d, hd⟩ := CurveDisc.exists_disc Q hq
  obtain ⟨e, he⟩ := exists_chart_above Q hq t
  have hi := base_injective Q hq t d e
  rw [baseMap_eq_pull] at hi
  refine ⟨hi, fun h => ?_⟩
  have hcard : Nat.card (stabilizer G (c, j)) = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨1, fun g => Subtype.ext ?_⟩
    have eq := mem_stabilizer_iff.mp g.property
    exact h g.val (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  have hidx : t.val.ramificationIdx D = 1 := (projection_indices G p c j).1.trans hcard
  obtain ⟨e', _, eq⟩ := realize_power Q hq t d hd e he (RingHom.id O)
    (fun _ => rfl) (by rw [hidx, pow_one, RingHom.id_apply])
  rw [baseMap_eq_pull] at eq
  intro z
  refine ⟨d.symm (e' z), e'.injective ?_⟩
  exact (DFunLike.congr_fun eq _).trans (d.apply_symm_apply (e' z))

end Liu1912.Fibre.Affine

