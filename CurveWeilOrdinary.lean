module

public import CurveWeilAt

/-! Ordinary global Weil points give the same normalized orders as
their images in the product of completed fields. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveWeilBase
open Quadratic CurveGlobal CurveScheme CurveQuotient CurveFibre AlgebraicGeometry CategoryTheory
open scoped TensorProduct Pointwise
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
variable {F E R : Type} [CommRing F] [CommRing E] [CommRing R]
  [Algebra F E] [Algebra F R] [Algebra F L] {n : ℕ}
theorem ordinary_test_at_L (σ : Fin n → L ⊗[F] E →ₐ[L] L) (j : Fin n) (z : E ⊗[F] L) :
    splitProjection σ L j (tensor F L E L z) = σ j (Algebra.TensorProduct.comm F E L z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a c =>
    rw [tensor_tmul, splitProjection_tmul, Algebra.TensorProduct.comm_tmul]
    have h : c ⊗ₜ[F] a = c • ((1 : L) ⊗ₜ[F] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
  {f : Y ⟶ X} [IsAffineHom f] {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {y : Y} {π : X ⟶ Spec (.of ℂ)} {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
  [MulAction G (Fin n)] (H : Ordinary ρ f hf (Fin n) y π d dc)
  (M : Presentation ρ f hf (Fin n) y dc L (L ⊗[F] E))
  [Finite (Points (toBase ρ f hf (Fin n)) (f y))]
  (w : ∀ z : Points (toBase ρ f hf (Fin n)) (f y), completedAt z.val ≃+* O)
  (W : Model F R E)
theorem globalOrdinary (q : R →ₐ[F] L) (j : Fin n) :
    (splitProjection M.σ L j (tensor F L E L (push F q W.universal).val)).order =
      FreeAbelianGroup.toFinsupp (valuation M.e w
        (Units.mapEquiv (Algebra.TensorProduct.comm F E L).toMulEquiv
          (push F q W.universal))) (H.points j) := by
  rw [ordinary_test_at_L]
  exact M.ordinary_order w H (Units.mapEquiv (Algebra.TensorProduct.comm F E L).toMulEquiv
    (push F q W.universal)) j

end Liu1912.CurveWeilBase
