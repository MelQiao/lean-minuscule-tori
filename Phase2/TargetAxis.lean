module

public import TargetDeck
public import TargetQuotient

/-! Evaluate an actual split cocharacter on a Laurent unit by pulling
back regular functions, then read its order in the integral lattice. -/

@[expose] public section
noncomputable section
namespace Liu1912.Target
open Quadratic Branch WithConv Coalgebra
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def atUnit (z : U) : AddMonoidAlgebra L ℤ →ₐ[L] L :=
  (AddMonoidAlgebra.lift L L ℤ) {
    toFun := fun x => (x.toAdd • z).toMul.val
    map_one' := by
      change ((0 : ℤ) • z).toMul.val = 1
      rw [zero_smul]
      rfl
    map_mul' := by
      intro x y
      exact congrArg (fun t : U => t.toMul.val)
        (map_add (zmultiplesHom U z) x.toAdd y.toAdd) }

theorem atUnit_mon (z : U) (m : ℤ) :
    atUnit z (mon ℤ m) = (m • z).toMul.val := by
  rw [atUnit, mon, AddMonoidAlgebra.lift_of]
  rfl

variable {A M : Type} [CommRing A] [HopfAlgebra L A] [AddCommGroup M]
  (e : AddMonoidAlgebra L M ≃ₐc[L] A)
  {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} (q : M ≃+ characters T)

/-- Points of the cocharacter ζ ∘ λ. -/
def cocharacter (f : M →+ ℤ) (z : U) : Points L A :=
  Additive.ofMul (toConv ((atUnit z).comp (axis e f).toAlgHom))

theorem cocharacter_value (f : M →+ ℤ) (z : U) (x : M) :
    ordinary e (cocharacter e f z) x = f x • z := by
  apply Additive.ext
  apply Units.ext
  rw [ordinary_value]
  change atUnit z (axis e f (e (mon M x))) = _
  rw [axis_mon, atUnit_mon]

theorem reindex_value (p : Points L A) (x : M) :
    ordinary (reindex q e) p (q x) = ordinary e p x := by
  apply Additive.ext
  apply Units.ext
  rw [ordinary_value, ordinary_value, reindex_mon, q.symm_apply_apply]

end Liu1912.Target

namespace Liu1912.Cartan.Based.Xmin
open Target Quadratic Branch Coalgebra
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r k}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked) (spanP : Function.Surjective (value P))
  {Ω : Type} [Field Ω] [Algebra L Ω] (W : ValuationSubring Ω) (hW : Dominates W)
  {A : Type} [CommRing A] [HopfAlgebra L A] [IsCocomm L A]
  (e : AddMonoidAlgebra L (P.rootSpan ℤ) ≃ₐc[L] A)

def ordinaryOrders : (Points L A ⧸ units W A) ≃+ Lattice P :=
  (ordinaryQ W hW (Target.reindex (rootCharacters c h spanP) e)).trans
    (ordinaryQuotient c h spanP)

theorem read_order (p : Points L A) (x : P.rootSpan ℤ) :
    ordinaryOrders c h spanP W hW e (QuotientAddGroup.mk' (units W A) p) x =
      ord (ordinary e p x) := by
  unfold ordinaryOrders
  rw [AddEquiv.trans_apply, ordinaryQ_mk, ordinaryQuotient_order, reindex_value]

theorem axis_order (f : Lattice P) (z : U) :
    ordinaryOrders c h spanP W hW e (QuotientAddGroup.mk' (units W A)
      (cocharacter e f.toAddMonoidHom z)) = ord z • f := by
  apply LinearMap.ext
  intro x
  rw [read_order, cocharacter_value, map_zsmul, LinearMap.smul_apply]
  exact mul_comm (f x) (ord z)

theorem axis_letter (i : Fin n) (z : U) (hz : ord z = 1) :
    ordinaryOrders c h spanP W hW e (QuotientAddGroup.mk' (units W A)
      (cocharacter e (integralLabels c h i).val.toAddMonoidHom z)) =
      (integralLabels c h i).val := by
  rw [axis_order, hz, one_smul]

end Liu1912.Cartan.Based.Xmin
