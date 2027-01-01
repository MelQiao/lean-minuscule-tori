module

public import TargetPoints

/-! The generic centralizer, by its defining functor of points.
The equation in the ambient group is imposed over all test algebras,
before choosing a local field, a character or a splitting. -/

@[expose] public section
noncomputable section
namespace Liu1912.Target
open Coalgebra Bialgebra WithConv
open scoped TensorProduct
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

abbrev GroupAt (F G D : Type) [Field F] [CommRing G] [Algebra F G]
    [CommRing D] [Algebra F D] := WithConv (G →ₐ[F] D)

variable {F G A V : Type} [Field F] [CommRing G] [HopfAlgebra F G]
  [CommRing A] [HopfAlgebra F A] [AddCommGroup V] [Module F V]

/-- The target D of a point need only be an F-algebra. The inverse
comes from the antipode of the coordinate Hopf algebra. -/
@[instance_reducible] def groupOver {D : Type} [CommRing D] [Algebra F D] : Group (GroupAt F G D) where
  inv p := toConv (p.ofConv.comp (HopfAlgebra.antipodeAlgHom F G))
  inv_mul_cancel p := by
    have h := AlgHom.comp_convMul_distrib p.ofConv (toConv (HopfAlgebra.antipodeAlgHom F G))
      (toConv (AlgHom.id F G))
    rw [AlgHom.antipode_id_cancel] at h
    apply WithConv.ext
    refine h.symm.trans ?_
    apply AlgHom.ext
    intro z
    rw [AlgHom.comp_apply, AlgHom.convOne_apply, AlgHom.convOne_apply, p.ofConv.commutes]

attribute [local instance 80] groupOver

def ambient (ι : G →ₐc[F] A) {D : Type} [CommRing D] [Algebra F D]
    (x : GroupAt F A D) : GroupAt F G D :=
  toConv (x.ofConv.comp ι.toAlgHom)

theorem ambient_mul (ι : G →ₐc[F] A) {D : Type} [CommRing D] [Algebra F D]
    (x y : GroupAt F A D) :
    ambient ι (x * y) = ambient ι x * ambient ι y :=
  WithConv.ext (AlgHom.convMul_comp_bialgHom_distrib x y ι)

/-- A represents the stabilizer of φ under the supplied adjoint action.
In Proposition 19.13 V is the twisted Lie algebra with its differential
factor at the generic point, and φ is the section f₋ + h. -/
structure Centralizer (F G A V : Type) [Field F] [CommRing G] [HopfAlgebra F G]
    [CommRing A] [HopfAlgebra F A] [AddCommGroup V] [Module F V] where
  phi : V
  ad : ∀ (D : Type) [CommRing D] [Algebra F D], MulAction (GroupAt F G D) (D ⊗[F] V)
  ι : G →ₐc[F] A
  mono : ∀ (D : Type) [CommRing D] [Algebra F D], Function.Injective (ambient ι (D := D))
  represents : ∀ (D : Type) [CommRing D] [Algebra F D] (x : GroupAt F G D),
    letI := ad D
    (∃ p, ambient ι p = x) ↔ x • ((1 : D) ⊗ₜ[F] phi) = ((1 : D) ⊗ₜ[F] phi)

namespace Centralizer
variable (C : Centralizer F G A V) (D : Type) [Field D] [Algebra F D]

def stabilizer : Subgroup (GroupAt F G D) :=
  letI := C.ad D
  MulAction.stabilizer _ ((1 : D) ⊗ₜ[F] C.phi)

theorem membership (x : GroupAt F G D) :
    x ∈ C.stabilizer D ↔ ∃ p, ambient C.ι p = x :=
  (C.represents D x).symm

def includePoint : GroupAt F A D ≃* C.stabilizer D where
  toEquiv := Equiv.ofBijective
    (fun p => (⟨ambient C.ι p, (C.membership D _).mpr ⟨p, rfl⟩⟩ : C.stabilizer D))
    ⟨fun _ _ h => C.mono D (congrArg Subtype.val h), by
      intro x
      obtain ⟨p, hp⟩ := (C.membership D x.val).mp x.property
      exact ⟨p, Subtype.ext hp⟩⟩
  map_mul' p q := Subtype.ext (ambient_mul C.ι p q)

def liftPoint : GroupAt F A D ≃* WithConv ((D ⊗[F] A) →ₐ[D] D) where
  toEquiv := (WithConv.equiv _).trans ((AlgHom.liftEquiv F D A D).trans (WithConv.equiv _).symm)
  map_mul' p q := by
    apply WithConv.ext
    apply (AlgHom.liftEquiv F D A D).symm.injective
    apply AlgHom.ext
    intro a
    change (AlgHom.liftEquiv F D A D (p * q).ofConv) ((1 : D) ⊗ₜ[F] a) =
      (toConv (AlgHom.liftEquiv F D A D p.ofConv) *
        toConv (AlgHom.liftEquiv F D A D q.ofConv)).ofConv ((1 : D) ⊗ₜ[F] a)
    change 1 * (p * q).ofConv a = _
    rw [one_mul, AlgHom.convMul_apply, AlgHom.convMul_apply, TensorProduct.comul_tmul,
      comul_one, ← (Coalgebra.Repr.arbitrary F a).eq]
    simp only [TensorProduct.tmul_sum, map_sum, Algebra.TensorProduct.one_def,
      TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
      Algebra.TensorProduct.lift_tmul]
    simp

def rational : Additive (C.stabilizer D) ≃+ Points D (D ⊗[F] A) :=
  MulEquiv.toAdditive ((C.includePoint D).symm.trans (liftPoint D))

theorem rational_apply (x : C.stabilizer D) (a : G) :
    points D _ (C.rational D (Additive.ofMul x)) ((1 : D) ⊗ₜ[F] C.ι a) = x.val.ofConv a := by
  change 1 * ((C.includePoint D).symm x).ofConv (C.ι a) = _
  rw [one_mul]
  exact congrArg (fun z : C.stabilizer D => z.val.ofConv a) ((C.includePoint D).apply_symm_apply x)

end Centralizer
end Liu1912.Target
