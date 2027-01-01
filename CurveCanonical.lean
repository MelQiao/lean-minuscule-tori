module

public import CurvePresent
public import CurveRealization

/-! The generic tensor product and the product of completed fields over
the geometric support have the same labelled readings. Existence is
computed on any affine open. Uniqueness uses both characterizations. -/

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

/-- The prescribed maps are the actual generic pullbacks, expanded at y.
The condition uses rational functions, not just regular ones. -/
def Generic (F : Type) [Field F] [Algebra X.functionField F] [Algebra F L]
    (dc : completedAt y ≃+* O) :
    letI := (genericPull l).toAlgebra
    Presentation ρ f hf (Fin n) y dc F (F ⊗[X.functionField] (Z).functionField) → Prop :=
  letI := (genericPull l).toAlgebra
  fun P => ∀ (j : Fin n) (a : F) (w : (Z).functionField),
    letI := label_surjective ρ f hf j
    P.σ j (a ⊗ₜ[X.functionField] w) =
      algebraMap F L a * expansion dc (genericPull (label ρ f hf j) w)

theorem generic_unique {F : Type} [Field F] [Algebra X.functionField F] [Algebra F L] :
    letI := (genericPull l).toAlgebra
    ∀ (P Q : Presentation ρ f hf (Fin n) y dc F (F ⊗[X.functionField] (Z).functionField)),
      Generic f ρ hf y F dc P → Generic f ρ hf y F dc Q →
      (∀ a b, (∀ j, P.σ j a = P.σ j b) → a = b) → P = Q := by
  let _ := (genericPull l).toAlgebra
  intro P Q hP hQ sep
  apply P.unique Q _ sep
  intro j
  apply AlgHom.ext
  intro a
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul a b => exact (hP j a b).trans (hQ j a b).symm

end Liu1912.CurveGlobal
