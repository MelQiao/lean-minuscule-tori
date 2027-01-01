module

public import ArrowWeights

/-! At a ramified fibre, a lift of a kernel divisor need not itself
be a relation. Even zero has a lift with nonzero integral weight.
This rules out replacing the image in (19.12) by a test on any lift. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveGlobal CurveWeilBase
open Target Quadratic Branch Coalgebra FreeAbelianGroup Arrow CurveScheme.FixedBase Curve
open CurveFibre
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
  {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r k}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked)
  [Finite (GroupOf η)] {X Y : Scheme.{0}}
  (ρ : GroupOf η →* Aut Y) (f : Y ⟶ X) [IsAffineHom f]
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (y : Y) (π : X ⟶ Spec (.of ℂ)) (d : completedAt (f y) ≃+* O)
  (dc : completedAt y ≃+* O) (s : GroupOf η) (b : Branch T)

theorem wrong_lift_test (hb : letI := labelAction η c h; ∀ j, s • j = b.s j)
    (H : letI := labelAction η c h; Reflected ρ f hf (Fin n) y π d dc s) :
    letI := labelAction η c h
    let δ := integralDivisor η c h ρ f hf y rfl
    ∃ m, δ m = 0 ∧ value P m ≠ 0 := by
  let _ := labelAction η c h
  obtain ⟨j, hj⟩ := Fibre.Affine.reflection_moves b
  let m := of (b.s j) - of j
  refine ⟨rename c h m, ?_, ?_⟩
  · apply (equivOfEquiv (H.points b hb)).symm.injective
    rw [integral_divisor, H.divisors, map_zero]
    dsimp only [m]
    rw [map_sub, sub_eq_zero]
    have eq := b.fixed (of j)
    rw [map_of_apply] at eq
    exact eq
  · dsimp only [m]
    rw [rename_value, map_sub, sub_ne_zero, integralValue, lift_apply_of, lift_apply_of]
    intro e
    exact hj ((integralLabels c h).injective (Subtype.ext e))

end Liu1912.Cartan.Based.Xmin
