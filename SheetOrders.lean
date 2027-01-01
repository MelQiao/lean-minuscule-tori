module

public import LocalFactors

/-! Assemble the pullbacks on the local factors of the finite cover.
The labelling and the action are on the same completed fibre. -/

@[expose] public section
noncomputable section
namespace Liu1912
namespace LocalFactors
open Quadratic FreeAbelianGroup

variable {Y : Type} {F : Y → Type} [∀ y, Field (F y)]

def component (a : (∀ y, F y)ˣ) (y : Y) : Additive (F y)ˣ :=
  Additive.ofMul (MulEquiv.piUnits a y)

/-- Take the divisor using the individual normalized orders *before* pulling back. -/
def divisorOn {Z : Type} [Finite Z] (v : ∀ y, Order (F y)) (l : Z → Y)
    (a : (∀ y, F y)ˣ) : Words Z :=
  let _ := Fintype.ofFinite Z
  Finsupp.toFreeAbelianGroup (Finsupp.equivFunOnFinite.symm fun z =>
    (v (l z)).val (component a (l z)))

theorem coeff {Z : Type} [Finite Z] (v : ∀ y, Order (F y)) (l : Z → Y)
    (a : (∀ y, F y)ˣ) (z : Z) :
    toFinsupp (divisorOn v l a) z = (v (l z)).val (component a (l z)) := by
  let _ := Fintype.ofFinite Z
  simp only [divisorOn, toFinsupp_toFreeAbelianGroup]
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun z => (v (l z)).val (component a (l z)))) z

theorem divisor_onto {Z : Type} [Finite Z] (v : ∀ y, Order (F y)) (l : Z ≃ Y) :
    Function.Surjective (divisorOn v l) := by
  intro d
  choose t ht using fun y => (v y).parameter
  let a := fun y => (toFinsupp d (l.symm y) • t y).toMul
  refine ⟨MulEquiv.piUnits.symm a, (equivFinsupp _).injective ?_⟩
  ext z
  change toFinsupp (divisorOn v l _) z = toFinsupp d z
  rw [coeff, component, MulEquiv.apply_symm_apply]
  change (v (l z)).val (toFinsupp d (l.symm (l z)) • t (l z)) = _
  rw [l.symm_apply_apply, map_zsmul, ht, zsmul_eq_mul, Int.cast_id, mul_one]

variable {n r : ℕ} [NeZero n] {k : ℤ} {B : Table n r k} (b : Branch B)
variable [∀ y, Algebra K (F y)]

def evalAt (y : Y) (i : F y →ₐ[K] L) : (∀ z, F z) →ₐ[K] L :=
  i.comp (Pi.evalAlgHom K F y)

/-- Pullbacks of local functions, indexed by the sheets of the generic fibre. -/
structure Cover (F : Y → Type) [∀ y, Field (F y)] [∀ y, Algebra K (F y)] where
  label : b.Point ≃ Y
  inc : ∀ j, F (label (b.proj j)) →ₐ[K] L
  v : ∀ y, Order (F y)
  regular : ∀ j, Regular (inc j) (v (label (b.proj j)))
  action : ∀ j a, evalAt _ (inc (b.s j)) a = twist (evalAt _ (inc j) a)
  distinct : Function.Injective (fun j => evalAt _ (inc j))

namespace Cover
variable {b} (C : Cover b F)

def place (j : Fin n) := C.label (b.proj j)
def projection (j : Fin n) := evalAt _ (C.inc j)

theorem fixed (j : Fin n) (h : b.s j = j) (x : F (C.place j)) :
    twist (C.inc j x) = C.inc j x := by
  classical
  let a := Function.update (fun y => (0 : F y)) (C.place j) x
  have H : C.projection (b.s j) a = twist (C.projection j a) := C.action j a
  rw [h] at H
  change C.inc j (a (C.place j)) = twist (C.inc j (a (C.place j))) at H
  rw [show a (C.place j) = x from Function.update_self _ _ _] at H
  exact H.symm

theorem moved (j : Fin n) (h : b.s j ≠ j) : ∃ x, twist (C.inc j x) ≠ C.inc j x := by
  by_contra! hn
  apply h
  apply C.distinct
  apply AlgHom.ext
  intro a
  exact (C.action j a).trans (hn _)

theorem images (j : Fin n) :
    (b.s j = j → (C.inc j).toRingHom.fieldRange = baseChange.fieldRange) ∧
    (b.s j ≠ j → Function.Surjective (C.inc j)) :=
  ⟨fun h => fixed_image _ (C.fixed j h), fun h => moved_image _ (C.moved j h)⟩

def tuple (a : (∀ y, F y)ˣ) (j : Fin n) : U :=
  pull (C.inc j) (component a (C.place j))

theorem equivariant (a : (∀ y, F y)ˣ) (j : Fin n) :
    C.tuple a (b.s j) = sigma (C.tuple a j) :=
  Additive.ext (Units.ext (C.action j a.val))

def div (a : (∀ y, F y)ˣ) : b.Div := divisorOn C.v C.label a

theorem pull_order (a : (∀ y, F y)ˣ) (j : Fin n) :
    ord (C.tuple a j) = b.pullOrder (C.div a) j := by
  rw [Branch.pullOrder, div, coeff]
  split
  next h => exact fixed_order (C.inc j) _ (C.fixed j h) (C.regular j) _
  next h =>
    rw [one_mul]
    exact moved_order (C.inc j) _ (C.moved j h) (C.regular j) _

theorem descent (a : (∀ y, F y)ˣ) :
    b.reduce disc (b.product disc (C.tuple a) (C.equivariant a)) = b.psi disc (C.div a) :=
  b.descent _ _ _ (C.equivariant a) (C.pull_order a)

end Cover
end LocalFactors
end Liu1912
