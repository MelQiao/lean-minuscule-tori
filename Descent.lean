module

public import FixedField
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-! Descent of rational points from a splitting of the coordinate ring.
K is the image of C((t)) in L = C((u)), t ↦ u². -/

@[expose] public section
noncomputable section
namespace Liu1912
namespace Quadratic
open TensorProduct

abbrev K := ↥baseChange.fieldRange

theorem fixed_base (x : K) : twist x.val = x.val :=
  (fixed_iff x.val).mpr x.property

def involution : L ≃ₐ[K] L :=
  AlgEquiv.ofRingEquiv (f := twistEquiv) fixed_base

variable {A : Type} [CommRing A] [Algebra K A]

abbrev Split (A : Type) [CommRing A] [Algebra K A] := L ⊗[K] A

def tau (A : Type) [CommRing A] [Algebra K A] : Split A →ₐ[K] Split A :=
  Algebra.TensorProduct.map involution.toAlgHom (AlgHom.id K A)

theorem tau_pure (l : L) (a : A) :
    tau A (l ⊗ₜ[K] a) = twist l ⊗ₜ[K] a := by
  rw [tau, Algebra.TensorProduct.map_tmul]
  rfl

def extend (p : A →ₐ[K] K) : Split A →ₐ[L] L :=
  Algebra.TensorProduct.lift (AlgHom.id L L) ((Algebra.ofId K L).comp p)
    (fun _ _ => Commute.all _ _)

theorem extend_pure (p : A →ₐ[K] K) (l : L) (a : A) :
    extend p (l ⊗ₜ[K] a) = l * (p a).val := by
  rw [extend, Algebra.TensorProduct.lift_tmul]
  rfl

theorem extend_injective : Function.Injective (extend (A := A)) := by
  intro p q h
  apply AlgHom.ext
  intro a
  apply Subtype.ext
  have he := DFunLike.congr_fun h (1 ⊗ₜ[K] a)
  rwa [extend_pure, extend_pure, one_mul, one_mul] at he

theorem extend_fixed (p : A →ₐ[K] K) (z : Split A) :
    extend p (tau A z) = twist (extend p z) := by
  change _ = involution (extend p z)
  induction z using TensorProduct.inductionOn with
  | add x y ih jh => rw [map_add, map_add, ih, jh, map_add, map_add]
  | tmul l a =>
    rw [tau_pure, extend_pure, extend_pure, map_mul]
    change _ = twist l * twist (p a).val
    rw [fixed_base]

def restrict (p : Split A →ₐ[L] L)
    (h : ∀ z, p (tau A z) = twist (p z)) : A →ₐ[K] K := by
  let q := (p.restrictScalars K).comp (Algebra.TensorProduct.includeRight (A := L))
  have hq (a : A) : q a ∈ baseChange.fieldRange := by
    apply (fixed_iff _).mp
    change twist (p (1 ⊗ₜ[K] a)) = p (1 ⊗ₜ[K] a)
    rw [← h, tau_pure, show twist 1 = 1 from map_one involution]
  exact {
    toFun := fun a => ⟨q a, hq a⟩
    map_zero' := Subtype.ext (map_zero q)
    map_one' := Subtype.ext (map_one q)
    map_add' := fun a d => Subtype.ext (map_add q a d)
    map_mul' := fun a d => Subtype.ext (map_mul q a d)
    commutes' := fun c => Subtype.ext (q.commutes c) }

theorem extend_restrict (p : Split A →ₐ[L] L) (h : ∀ z, p (tau A z) = twist (p z)) :
    extend (restrict p h) = p := by
  apply Algebra.TensorProduct.ext'
  intro l a
  rw [extend_pure]
  change l * p (1 ⊗ₜ[K] a) = p (l ⊗ₜ[K] a)
  rw [← smul_eq_mul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable {M : Type} [AddCommGroup M]

def mon (M : Type) [AddCommGroup M] (x : M) : AddMonoidAlgebra L M :=
  AddMonoidAlgebra.of L M (Multiplicative.ofAdd x)

/-- The input is a splitting of the affine coordinate algebra over L together
with the action on its character monomials. No point-level descent is assumed. -/
structure Chart (A : Type) [CommRing A] [Algebra K A] (s : M → M) where
  split : AddMonoidAlgebra L M ≃ₐ[L] Split A
  action : ∀ x, tau A (split (mon M x)) = split (mon M (s x))

namespace Chart
variable {s : M → M} (C : Chart A s)

def eval (p : Split A →ₐ[L] L) : M →+ U :=
  let g := (AddMonoidAlgebra.lift L L M).symm (p.comp C.split.toAlgHom)
  AddMonoidHom.mk' (fun x => Additive.ofMul (g.toHomUnits (Multiplicative.ofAdd x)))
    (fun x y => Additive.ext (map_mul g.toHomUnits (Multiplicative.ofAdd x)
      (Multiplicative.ofAdd y)))

theorem eval_val (p : Split A →ₐ[L] L) (x : M) :
    (C.eval p x).toMul.val = p (C.split (mon M x)) := rfl

def point (a : M →+ U) : Split A →ₐ[L] L :=
  let g : Multiplicative M →* L :=
    { toFun := fun x => (a x.toAdd).toMul.val
      map_one' := by change (a 0).toMul.val = 1; rw [map_zero]; rfl
      map_mul' := by
        intro x y
        change (a (x.toAdd + y.toAdd)).toMul.val = _
        rw [map_add]
        rfl }
  ((AddMonoidAlgebra.lift L L M) g).comp C.split.symm.toAlgHom

theorem point_mon (a : M →+ U) (x : M) :
    C.point a (C.split (mon M x)) = (a x).toMul.val := by
  simp only [point, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
    mon, AddMonoidAlgebra.lift_of]
  rfl

theorem eval_point (a : M →+ U) : C.eval (C.point a) = a := by
  apply AddMonoidHom.ext
  intro x
  exact Additive.ext (Units.ext (C.point_mon a x))

theorem ext_mon {p q : Split A →ₐ[L] L}
    (h : ∀ x, p (C.split (mon M x)) = q (C.split (mon M x))) : p = q := by
  have he : p.comp C.split.toAlgHom = q.comp C.split.toAlgHom := by
    apply (AddMonoidAlgebra.lift L L M).symm.injective
    apply MonoidHom.ext
    intro x
    exact h x.toAdd
  apply AlgHom.ext
  intro z
  obtain ⟨w, rfl⟩ := C.split.surjective z
  exact DFunLike.congr_fun he w

theorem point_eval (p : Split A →ₐ[L] L) : C.point (C.eval p) = p :=
  C.ext_mon (fun x => (C.point_mon _ x).trans (C.eval_val p x))

def conjugate (p : Split A →ₐ[L] L) : Split A →ₐ[L] L where
  toRingHom := (involution.toRingEquiv.toRingHom.comp p.toRingHom).comp (tau A).toRingHom
  commutes' l := by
    change twist (p (tau A (l ⊗ₜ[K] (1 : A)))) = l
    rw [tau_pure]
    have h : p (twist l ⊗ₜ[K] (1 : A)) = twist l := p.commutes (twist l)
    rw [h]
    exact twist_twice l

theorem point_fixed (a : M →+ U) (ha : ∀ x, a (s x) = sigma (a x)) (z : Split A) :
    C.point a (tau A z) = twist (C.point a z) := by
  have he : conjugate (C.point a) = C.point a := by
    apply C.ext_mon
    intro x
    change twist (C.point a (tau A (C.split (mon M x)))) = _
    rw [C.action, point_mon, point_mon, ha]
    exact twist_twice _
  have h := DFunLike.congr_fun he z
  change twist (C.point a (tau A z)) = C.point a z at h
  rw [← h, twist_twice]

def rational : (A →ₐ[K] K) ≃ {a : M →+ U // ∀ x, a (s x) = sigma (a x)} where
  toFun p := ⟨C.eval (extend p), by
    intro x
    apply Additive.ext
    apply Units.ext
    change _ = twist (C.eval (extend p) x).toMul.val
    rw [eval_val, eval_val, ← C.action, extend_fixed]⟩
  invFun a := restrict (C.point a.val) (C.point_fixed a.val a.property)
  left_inv p := by
    apply extend_injective
    exact (extend_restrict _ _).trans (C.point_eval (extend p))
  right_inv a := by
    apply Subtype.ext
    change C.eval (extend (restrict _ _)) = a.val
    rw [extend_restrict, eval_point]

end Chart
end Quadratic
end Liu1912
