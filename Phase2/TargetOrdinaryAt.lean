module

public import TargetAxis
public import TargetBranch

/-! Read the class of a genuine stabilizer element. At a split place
the cocharacter is evaluated on the given unit before taking its class. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open Target Quadratic Branch Coalgebra
open scoped TensorProduct
attribute [local instance 80] groupOver
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r k}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked) (spanP : Function.Surjective (value P))
  {F G A V Ω : Type} [Field F] [CommRing G] [HopfAlgebra F G]
  [CommRing A] [HopfAlgebra F A] [IsCocomm F A] [AddCommGroup V] [Module F V]
  (C : Centralizer F G A V) [Algebra F L]
  [Field Ω] [Algebra L Ω] (W : ValuationSubring Ω) (hW : Dominates W)
  (e : AddMonoidAlgebra L (P.rootSpan ℤ) ≃ₐc[L] L ⊗[F] A)

def ordinaryAt : C.Q L W ≃+ Lattice P :=
  (C.compare L W).trans (ordinaryOrders c h spanP W hW (A := L ⊗[F] A) e)

theorem ordinary_class (p : C.Local L) (x : P.rootSpan ℤ) :
    ordinaryAt c h spanP C W hW e (C.classOf L W p) x =
      ord (ordinary (A := L ⊗[F] A) e (C.rational L p) x) := by
  unfold ordinaryAt
  rw [AddEquiv.trans_apply, Centralizer.compare_class]
  have he := read_order c h spanP W hW (A := L ⊗[F] A) e (C.rational L p) x
  exact he

/-- A point of the stabilizer obtained by applying ζ ∘ λ to z. -/
def axisAt (l : Lattice P) (z : U) : C.Local L :=
  (C.rational L).symm (cocharacter (A := L ⊗[F] A) e l.toAddMonoidHom z)

theorem ordinary_axis (l : Lattice P) (z : U) :
    ordinaryAt c h spanP C W hW e (C.classOf L W (axisAt C e l z)) = ord z • l := by
  unfold ordinaryAt
  rw [AddEquiv.trans_apply, Centralizer.compare_class, axisAt, AddEquiv.apply_symm_apply]
  have he := axis_order c h spanP W hW (A := L ⊗[F] A) e l z
  exact he

theorem ordinary_letter (i : Fin n) (z : U) (hz : ord z = 1) :
    ordinaryAt c h spanP C W hW e
      (C.classOf L W (axisAt C e (integralLabels c h i).val z)) =
      (integralLabels c h i).val := by
  rw [ordinary_axis, hz, one_smul]

variable {E : Type} [Field E] [Algebra F E]
  (J : C.Normalization E (P.rootSpan ℤ)) (v : E →ₐ[F] L)

omit [IsCocomm F A] [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced] in
/-- Test the actual point on any coordinate of the original generic
centralizer, before orders or a quotient intervene. -/
theorem axis_generic (l : Lattice P) (z : U) (a : A) :
    ((C.includePoint L).symm (axisAt C (specialize v J.split) l z).toMul).ofConv a =
      atUnit z (AddMonoidAlgebra.mapRingHom ℤ v.toRingHom
        (atLabel J.split l.toAddMonoidHom a)) := by
  have hp := (C.rational L).apply_symm_apply
    (cocharacter (A := L ⊗[F] A) (specialize v J.split) l.toAddMonoidHom z)
  have hh := congrArg (fun p => points L (L ⊗[F] A) p (1 ⊗ₜ[F] a)) hp
  change 1 * ((C.includePoint L).symm (axisAt C (specialize v J.split) l z).toMul).ofConv a =
    atUnit z (Target.axis (A := L ⊗[F] A) (specialize v J.split) l.toAddMonoidHom (1 ⊗ₜ[F] a)) at hh
  rwa [one_mul, axis_specialize] at hh

end Liu1912.Cartan.Based.Xmin
