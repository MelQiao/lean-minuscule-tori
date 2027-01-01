module

public import SheetOrders

/-! The projection characters of Res(E/K) Gm are the components of
the universal invertible element. This fixes their normalization before
any point evaluation, choice of order, or application of a character. -/

@[expose] public section
noncomputable section
namespace Liu1912
open Quadratic TensorProduct

variable (R E : Type) [CommRing R] [Algebra K R] [CommRing E] [Algebra K E]

/-- The representing property, written using the image of the identity.
Tensor factors are ordered E first and the test algebra second. -/
structure Weil where
  universal : (E ⊗[K] R)ˣ
  represents : ∀ (D : Type) [CommRing D] [Algebra K D], Function.Bijective
    (fun p : R →ₐ[K] D => Units.map
      (Algebra.TensorProduct.map (AlgHom.id K E) p).toRingHom.toMonoidHom universal)

namespace Weil
variable {R E} (W : Weil R E)

def specialize (p : R →ₐ[K] K) : E ⊗[K] R →ₐ[K] E :=
  (Algebra.TensorProduct.rid K K E).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K E) p)

def points : (R →ₐ[K] K) ≃ Eˣ :=
  (Equiv.ofBijective _ (W.represents K)).trans
    (Units.mapEquiv (Algebra.TensorProduct.rid K K E).toMulEquiv).toEquiv

def coordinate (i : E →ₐ[K] L) : (Split R)ˣ :=
  Units.map (Algebra.TensorProduct.map i (AlgHom.id K R)).toRingHom.toMonoidHom W.universal

theorem evaluation (p : R →ₐ[K] K) (i : E →ₐ[K] L) :
    Quadratic.extend p (W.coordinate i).val = i (W.points p).val := by
  suffices ∀ z : E ⊗[K] R, Quadratic.extend p
      (Algebra.TensorProduct.map i (AlgHom.id K R) z) = i (specialize p z) from
    this W.universal.val
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y ih jh => rw [map_add, map_add, ih, jh, map_add, map_add]
  | tmul a x =>
    rw [Algebra.TensorProduct.map_tmul, extend_pure, specialize, AlgHom.comp_apply,
      Algebra.TensorProduct.map_tmul]
    change i a * (p x).val = i (p x • a)
    rw [map_smul, mul_comm]
    rfl

end Weil

namespace LocalFactors.Cover
open FreeAbelianGroup
variable {R} {Y : Type} {F : Y → Type} [∀ y, Field (F y)] [∀ y, Algebra K (F y)]
variable {n r : ℕ} [NeZero n] {k : ℤ} {B : Table n r k} {b : Branch B}
variable (C : Cover b F) (W : Weil R (∀ y, F y))

def project (p : R →ₐ[K] K) (j : Fin n) : U :=
  Additive.ofMul (Units.map (Quadratic.extend p).toRingHom.toMonoidHom
    (W.coordinate (C.projection j)))

theorem project_eq (p : R →ₐ[K] K) : C.project W p = C.tuple (W.points p) := by
  funext j
  exact Additive.ext (Units.ext (W.evaluation p (C.projection j)))

theorem project_order (p : R →ₐ[K] K) (j : Fin n) :
    ord (C.project W p j) = b.pullOrder (C.div (W.points p)) j := by
  rw [project_eq, pull_order]

theorem all_divisors : Function.Surjective (fun p => C.div (W.points p)) :=
  (divisor_onto C.v C.label).comp W.points.surjective

/-- Test a proposed split chart on regular functions, not only after applying
the torus morphism or passing to the quotient by units. -/
def Standard (S : Source b R) : Prop :=
  ∀ j, S.split (mon _ (of j)) = (W.coordinate (C.projection j)).val

variable {A P : Type} [CommRing A] [Algebra K A] [AddCommGroup P]
variable {T : AffineTorus b A P} {S : Source b R}

theorem standard_tuple (h : C.Standard W S) (p : R →ₐ[K] K) :
    S.tuple p = C.tuple (W.points p) := by
  funext j
  apply Additive.ext
  apply Units.ext
  change Quadratic.extend p (S.split (mon _ (of j))) = _
  rw [h j]
  exact W.evaluation p (C.projection j)

theorem induced (h : C.Standard W S) (M : Transfer T S)
    (ψ : b.Div →+ (P ⧸ T.integral)) (hψ : M.Induces ψ) (p : R →ₐ[K] K) :
    ψ (C.div (W.points p)) = QuotientAddGroup.mk' T.integral (M.onPoints p) := by
  apply hψ
  intro j
  rw [C.standard_tuple W h, pull_order]

end LocalFactors.Cover
end Liu1912
