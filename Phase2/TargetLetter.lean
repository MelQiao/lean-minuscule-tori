module

public import TargetAxis
public import CurveWeilParameter

/-! A basis cocharacter of the generic Weil restriction is tested
on its universal unit. Evaluate that one cocharacter after any field
embedding and compare it with the actual local projections. -/

@[expose] public section
noncomputable section
namespace Liu1912.Target
open Quadratic CurveGlobal CurveWeilBase
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {F H E R : Type} [Field F] [Field H] [Algebra F H] [Algebra F L]
  [CommRing E] [Algebra F E] [CommRing R] [Algebra F R]
  (W : Model F R E)
  (δ : H ⊗[F] R →ₐ[H] AddMonoidAlgebra H ℤ)
  (w : H →ₐ[F] L) (z : U)

/-- The projection of the generic universal unit on a specified sheet. -/
def sheet (u : E →ₐ[F] H) : H ⊗[F] R :=
  Algebra.TensorProduct.map u (AlgHom.id F R) W.universal.val

def evaluateLetter : H ⊗[F] R →+* L :=
  (atUnit z).toRingHom.comp ((AddMonoidAlgebra.mapRingHom ℤ w.toRingHom).comp δ.toRingHom)

theorem evaluate_scalar (a : H) :
    evaluateLetter δ w z (algebraMap H (H ⊗[F] R) a) = w a := by
  change atUnit z (AddMonoidAlgebra.mapRingHom ℤ w.toRingHom (δ _)) = _
  rw [δ.commutes]
  change atUnit z (AddMonoidAlgebra.mapRingHom ℤ w.toRingHom (.single 0 a)) = _
  rw [AddMonoidAlgebra.mapRingHom_single]
  exact (atUnit z).commutes (w a)

def evaluateMap : H ⊗[F] R →ₐ[F] L :=
  { evaluateLetter δ w z with
    commutes' := fun a => by
      change evaluateLetter δ w z (algebraMap F (H ⊗[F] R) a) = _
      rw [IsScalarTower.algebraMap_apply F H (H ⊗[F] R)]
      exact (evaluate_scalar δ w z _).trans (w.commutes a) }

def representative : R →ₐ[F] L :=
  (evaluateMap δ w z).comp Algebra.TensorProduct.includeRight

theorem evaluate_tensor (a : H) (r : R) :
    evaluateLetter δ w z (a ⊗ₜ[F] r) = w a * representative δ w z r := by
  have he : a ⊗ₜ[F] r = algebraMap H (H ⊗[F] R) a * (1 ⊗ₜ[F] r) := by
    rw [← Algebra.smul_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [he, map_mul, evaluate_scalar]
  rfl

theorem read_sheet (σ : L ⊗[F] E →ₐ[L] L) (u : E →ₐ[F] H)
    (read : ∀ a x, σ (a ⊗ₜ[F] x) = a * w (u x)) :
    σ (weilUnit W (representative δ w z)).val = evaluateLetter δ w z (sheet W u) := by
  let q := representative δ w z
  change σ (Algebra.TensorProduct.comm F E L (change F E q W.universal.val)) =
    evaluateLetter δ w z (Algebra.TensorProduct.map u (AlgHom.id F R) W.universal.val)
  generalize W.universal.val = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add]
  | tmul a r =>
    rw [change, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul, read,
      Algebra.TensorProduct.map_tmul, evaluate_tensor, mul_comm]
    rfl

theorem evaluate_exponent (x : H ⊗[F] R) (m : ℤ) (hx : δ x = .single m 1) :
    evaluateLetter δ w z x = (m • z).toMul.val := by
  change atUnit z (AddMonoidAlgebra.mapRingHom ℤ w.toRingHom (δ x)) = _
  rw [hx, AddMonoidAlgebra.mapRingHom_single, map_one]
  exact atUnit_mon z m

variable {n : ℕ} (u : Fin n → E →ₐ[F] H) (i : Fin n)

/-- The i-th cocharacter of the generic source. Its pullback on a
sheet is the coordinate X if k = i, and the constant 1 otherwise. -/
def BasisAxis : Prop :=
  ∀ k, δ (sheet W (u k)) = .single (if k = i then 1 else 0) 1

theorem single_representative
    (basis : BasisAxis W δ u i)
    (σ : Fin n → L ⊗[F] E →ₐ[L] L)
    (sep : ∀ {a b}, (∀ k, σ k a = σ k b) → a = b)
    (j : Fin n) (g : Fin n → Fin n) (index : ∀ k, g k = i ↔ k = j)
    (read : ∀ k a x, σ k (a ⊗ₜ[F] x) = a * w (u (g k) x))
    (q : R →ₐ[F] L) (main : σ j (weilUnit W q).val = z.toMul.val)
    (rest : ∀ k, k ≠ j → σ k (weilUnit W q).val = 1) :
    q = representative δ w z := by
  apply (weilUnit_bijective W).injective
  apply Units.ext
  apply sep
  intro k
  rw [read_sheet W δ w z (σ k) (u (g k)) (read k), evaluate_exponent δ w z _ _ (basis (g k))]
  by_cases hk : k = j
  · rw [ite_eq_left ((index k).mpr hk), one_smul, hk, main]
  · rw [ite_eq_right (mt (index k).mp hk), zero_smul, rest k hk]
    rfl

end Liu1912.Target
