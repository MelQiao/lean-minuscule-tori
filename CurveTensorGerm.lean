module

public import CurveLaurentMap

/-! The geometric germ of a pure tensor at an actual point of the
quotient. Its second factor uses the stalk of the middle curve itself,
before acting on it by the map from the upper curve. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveGlobal
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveTensor
open Curve Fibre.Affine Quadratic LocalFactors CurveFibre
open scoped TensorProduct Pointwise

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f]
  {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (y : Y)
  {n : ℕ} [MulAction G (Fin n)]
  [MulAction.IsPretransitive G (Fin n)]
  {dc : completedAt y ≃+* O}

local notation "Z" => (quotient ρ f hf (Fin n))
local notation "l" => (toBase ρ f hf (Fin n))

variable [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral (quotient ρ f hf (Fin n))]
  [AlgebraicGeometry.Surjective (toBase ρ f hf (Fin n))]

variable [IsLocallyNoetherian (quotient ρ f hf (Fin n))]
  {π : X ⟶ Spec (.of ℂ)} {d : completedAt (f y) ≃+* O}

set_option maxHeartbeats 700000 in
theorem tensor_germ {F : Type} [Field F] [Algebra X.functionField F] [Algebra F L]
    (j : Fin n) {lo hi : O →+* O} (A : TwoMaps ρ f hf y j π d dc lo hi)
    (τ : L →+* L) (hτ : ∀ u : O, (hi u : L) = τ (u : L))
    (κ : F →+* L) (hκ : ∀ a, τ (κ a) = algebraMap F L a) :
    letI := (genericPull l).toAlgebra
    ∀ (P : Presentation ρ f hf (Fin n) y dc F (F ⊗[X.functionField] (Z).functionField)),
      Generic f ρ hf y F dc P →
      ∃ v : completedAt (label ρ f hf j y) ≃+* O,
        ComplexDisc (l ≫ π) (label ρ f hf j y) v ∧
        (∀ b, v (completedPull l (label_over ρ f hf y j) b) = lo (d b)) ∧
        ∀ (a : F) (w : (Z).functionField),
          series (atLabel ρ f hf y j) v (P.e (a ⊗ₜ[X.functionField] w)) =
            κ a * expansion v w := by
  let _ := (genericPull l).toAlgebra
  have := label_surjective ρ f hf j
  intro P hP
  obtain ⟨v, hv, hlow, hup⟩ := A
  have hu (z : completedAt (label ρ f hf j y)) :
      (dc (completedPull (label ρ f hf j) (rfl : label ρ f hf j y = label ρ f hf j y) z) : L)
        = τ (v z : L) := by
    rw [completedPull_rfl, hup, hτ]
  have hr : P.localRead j = τ.comp (series (atLabel ρ f hf y j) v) := by
    apply regular_ext l (f y)
    intro a
    exact (P.localRead_regular j a).trans ((hu _).trans
      (congrArg τ (series_regular (atLabel ρ f hf y j) v a).symm))
  refine ⟨v, hv, hlow, fun a w => τ.injective ?_⟩
  have e := (P.localRead_apply j (a ⊗ₜ[X.functionField] w)).trans (hP j a w)
  rw [hr, RingHom.comp_apply] at e
  rw [e, map_mul, hκ, expansion_pull _ _ _ _ τ hu]


theorem ramified_germ [Algebra X.functionField K] {s : G}
    (H : Reflected ρ f hf (Fin n) y π d dc s) (j : Fin n) :
    letI := (genericPull l).toAlgebra
    ∀ (P : Presentation ρ f hf (Fin n) y dc K (K ⊗[X.functionField] (Z).functionField)),
      Generic f ρ hf y K dc P →
      ∃ v : completedAt (label ρ f hf j y) ≃+* O,
        ComplexDisc (l ≫ π) (label ρ f hf j y) v ∧
        (∀ b, v (completedPull l (label_over ρ f hf y j) b) =
          if s • j = j then d b else discBaseChange (d b)) ∧
        ∀ (a : K) (w : (Z).functionField),
          series (atLabel ρ f hf y j) v (P.e (a ⊗ₜ[X.functionField] w)) =
            (if s • j = j then evenField.symm a else algebraMap K L a) * expansion v w := by
  let _ := (genericPull l).toAlgebra
  intro P hP
  by_cases h : s • j = j
  · have he (a : K) : baseChange (evenField.symm a) = algebraMap K L a :=
      congrArg (algebraMap K L) (evenField.apply_symm_apply a)
    simp only [ite_eq_left h]
    exact tensor_germ f ρ hf y j (H.fixed j h) baseChange coe_discBaseChange
      evenField.symm.toRingHom he P hP
  · simp only [ite_eq_right h]
    exact tensor_germ f ρ hf y j (H.moved j h) (RingHom.id _) (fun _ => rfl)
      (algebraMap K L) (fun _ => rfl) P hP

theorem ordinary_germ [Algebra X.functionField L]
    (H : Ordinary ρ f hf (Fin n) y π d dc) (j : Fin n) :
    letI := (genericPull l).toAlgebra
    ∀ (P : Presentation ρ f hf (Fin n) y dc L (L ⊗[X.functionField] (Z).functionField)),
      Generic f ρ hf y L dc P →
      ∃ v : completedAt (label ρ f hf j y) ≃+* O,
        ComplexDisc (l ≫ π) (label ρ f hf j y) v ∧
        (∀ b, v (completedPull l (label_over ρ f hf y j) b) = d b) ∧
        ∀ (a : L) (w : (Z).functionField),
          series (atLabel ρ f hf y j) v (P.e (a ⊗ₜ[X.functionField] w)) = a * expansion v w :=
  tensor_germ f ρ hf y j (H.maps j) (RingHom.id _) (fun _ => rfl)
    (RingHom.id L) (fun _ => rfl)


end Liu1912.CurveGlobal
