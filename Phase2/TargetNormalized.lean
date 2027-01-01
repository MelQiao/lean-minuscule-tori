module

public import TargetCentralizer
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The normalization from Construction 19.3(3). Only the induced
torus isomorphism is rational over the generic splitting field.
A conjugating element is required over a geometric point only. -/

@[expose] public section
noncomputable section
namespace Liu1912.Target.Centralizer
open Coalgebra Bialgebra WithConv
open scoped TensorProduct
attribute [local instance 80] groupOver
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {F G A V E M : Type} [Field F] [CommRing G] [HopfAlgebra F G]
  [CommRing A] [HopfAlgebra F A] [AddCommGroup V] [Module F V] [Field E]
  [Algebra F E] [AddCommGroup M] (C : Centralizer F G A V)

local notation "Ω" => AlgebraicClosure E

/-- The Cartan torus has character lattice M. Its given inclusion is
read over E. The two sides of the conjugation equation are points in
the ambient group, evaluated using the generic inclusion C.ι. -/
def inducedByInner (j : E ⊗[F] G →ₐc[E] AddMonoidAlgebra E M) (t : E ⊗[F] V)
    (e : AddMonoidAlgebra E M ≃ₐc[E] E ⊗[F] A) : Prop :=
  letI := C.ad Ω
  let geometric := TensorProduct.map (IsScalarTower.toAlgHom F E Ω).toLinearMap
    (LinearMap.id (R := F) (M := V)) t
  ∃ g : GroupAt F G Ω, g • geometric = ((1 : Ω) ⊗ₜ[F] C.phi) ∧
    ∀ p : AddMonoidAlgebra E M →ₐ[E] Ω,
      ambient C.ι (toConv ((AlgHom.liftEquiv F E A Ω).symm
        (p.comp e.symm.toAlgEquiv.toAlgHom))) =
      g * toConv ((AlgHom.liftEquiv F E G Ω).symm (p.comp j.toAlgHom)) * g⁻¹

/-- E is the function field of the cameral curve. The given value
t is the tautological regular section in the trivialization at its
generic point. This existence and uniqueness is the cited input. -/
structure Normalization (C : Centralizer F G A V) (E M : Type) [Field E] [Algebra F E]
    [AddCommGroup M] where
  cartan : E ⊗[F] G →ₐc[E] AddMonoidAlgebra E M
  t : E ⊗[F] V
  unique : ∃! e, C.inducedByInner cartan t e

namespace Normalization
variable {C} (N : C.Normalization E M)

/-- Inverse of the pullback of the author's isomorphism. -/
def split : AddMonoidAlgebra E M ≃ₐc[E] E ⊗[F] A :=
  N.unique.exists.choose

theorem inner : C.inducedByInner N.cartan N.t N.split := N.unique.exists.choose_spec

theorem rigid (e : AddMonoidAlgebra E M ≃ₐc[E] E ⊗[F] A)
    (h : C.inducedByInner N.cartan N.t e) : e = N.split :=
  N.unique.unique h N.inner

end Normalization
end Liu1912.Target.Centralizer
